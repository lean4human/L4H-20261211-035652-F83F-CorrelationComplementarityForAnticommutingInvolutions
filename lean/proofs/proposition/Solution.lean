import Target

open Matrix
open scoped ComplexOrder

/-- For pairwise anticommuting involutions, the square of a real linear combination
`H = ∑ c_l Q_l` is the scalar matrix `(∑ c_l ^ 2) • 1`. -/
theorem wp_double_sum {d : Type} [Fintype d] [DecidableEq d] {r : ℕ}
    (Q : Fin r → Matrix d d ℂ) (c : Fin r → ℝ)
    (hsq : ∀ l, Q l * Q l = 1)
    (hanti : ∀ l m, l ≠ m → Q l * Q m = -(Q m * Q l)) :
    (∑ l, c l • Q l) * (∑ m, c m • Q m) = (∑ l, c l ^ 2) • (1 : Matrix d d ℂ) := by
  have hexp : (∑ l, c l • Q l) * (∑ m, c m • Q m)
      = ∑ l, ∑ m, (c l * c m) • (Q l * Q m) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact smul_mul_smul_comm (c l) (Q l) (c m) (Q m)
  have hswap : (∑ l, ∑ m, (c l * c m) • (Q l * Q m))
      = ∑ l, ∑ m, (c m * c l) • (Q m * Q l) := Finset.sum_comm
  have hpair : ∀ l m, (c l * c m) • (Q l * Q m) + (c m * c l) • (Q m * Q l)
      = if l = m then (2 * c l ^ 2) • (1 : Matrix d d ℂ) else 0 := by
    intro l m
    by_cases h : l = m
    · subst h
      rw [if_pos rfl, hsq, ← add_smul]
      congr 1
      ring
    · rw [if_neg h, hanti l m h, mul_comm (c m) (c l), smul_neg, neg_add_cancel]
  have h2 : (∑ l, ∑ m, (c l * c m) • (Q l * Q m)) + (∑ l, ∑ m, (c l * c m) • (Q l * Q m))
      = (2 * ∑ l, c l ^ 2) • (1 : Matrix d d ℂ) := by
    calc (∑ l, ∑ m, (c l * c m) • (Q l * Q m)) + (∑ l, ∑ m, (c l * c m) • (Q l * Q m))
        = (∑ l, ∑ m, (c l * c m) • (Q l * Q m)) + (∑ l, ∑ m, (c m * c l) • (Q m * Q l)) := by
          rw [← hswap]
      _ = ∑ l, ∑ m, ((c l * c m) • (Q l * Q m) + (c m * c l) • (Q m * Q l)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.sum_add_distrib]
      _ = ∑ l, ∑ m, (if l = m then (2 * c l ^ 2) • (1 : Matrix d d ℂ) else 0) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          refine Finset.sum_congr rfl fun m _ => ?_
          exact hpair l m
      _ = ∑ l, (2 * c l ^ 2) • (1 : Matrix d d ℂ) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          simp
      _ = (2 * ∑ l, c l ^ 2) • (1 : Matrix d d ℂ) := by
          rw [Finset.mul_sum, Finset.sum_smul]
  rw [hexp]
  have key : (2 : ℝ) • (∑ l, ∑ m, (c l * c m) • (Q l * Q m))
      = (2 : ℝ) • ((∑ l, c l ^ 2) • (1 : Matrix d d ℂ)) := by
    rw [two_smul, h2, smul_smul]
  have h2ne : (2 : ℝ) ≠ 0 := two_ne_zero
  calc (∑ l, ∑ m, (c l * c m) • (Q l * Q m))
      = (2 : ℝ)⁻¹ • ((2 : ℝ) • (∑ l, ∑ m, (c l * c m) • (Q l * Q m))) := by
        rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul]
    _ = (2 : ℝ)⁻¹ • ((2 : ℝ) • ((∑ l, c l ^ 2) • (1 : Matrix d d ℂ))) := by rw [key]
    _ = (∑ l, c l ^ 2) • (1 : Matrix d d ℂ) := by
        rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul]

/-- Correlation complementarity: with `a_l = Re Tr(ρ Q_l)`, `s = ∑ a_l ^ 2` and
`H = ∑ a_l Q_l`, one has `H * H = s • 1`; positivity of `Tr(ρ (H - s)^2) = s - s ^ 2`
gives `s ≤ 1`. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro d _ _ r Q ρ hH hsq hanti hρ htr
  obtain ⟨a, ha⟩ : ∃ a : Fin r → ℝ, ∀ l, a l = (ρ * Q l).trace.re := ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ∑ l, a l ^ 2 := ⟨_, rfl⟩
  have hgoal : ∑ l, ((ρ * Q l).trace.re) ^ 2 = s := by
    rw [hs]
    exact Finset.sum_congr rfl fun l _ => by rw [ha l]
  rw [hgoal]
  obtain ⟨H, hHdef⟩ : ∃ H : Matrix d d ℂ, H = ∑ l, a l • Q l := ⟨_, rfl⟩
  have hHH : H * H = s • (1 : Matrix d d ℂ) := by
    rw [hHdef, hs]
    exact wp_double_sum Q a hsq hanti
  have hHh : Hᴴ = H := by
    rw [hHdef, conjTranspose_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [conjTranspose_smul, (hH l).eq, star_trivial]
  obtain ⟨K, hKdef⟩ : ∃ K : Matrix d d ℂ, K = H - s • (1 : Matrix d d ℂ) := ⟨_, rfl⟩
  have hKh : Kᴴ = K := by
    rw [hKdef, conjTranspose_sub, hHh, conjTranspose_smul, conjTranspose_one, star_trivial]
  have hKK : K * K = (s + s ^ 2) • (1 : Matrix d d ℂ) - (2 * s) • H := by
    rw [hKdef]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hHH,
      smul_smul]
    module
  have hpos : 0 ≤ (ρ * (K * K)).trace := by
    have h1 := (hρ.mul_mul_conjTranspose_same K).trace_nonneg
    rw [hKh, trace_mul_cycle, trace_mul_comm] at h1
    exact h1
  have hρH : (ρ * H).trace.re = s := by
    rw [hHdef, Finset.mul_sum, trace_sum, Complex.re_sum, hs]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_smul, trace_smul, Complex.smul_re, ← ha l, smul_eq_mul, sq]
  have hval : (ρ * (K * K)).trace.re = s - s ^ 2 := by
    rw [hKK, mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one, trace_sub, trace_smul,
      trace_smul, htr, Complex.sub_re, Complex.smul_re, Complex.smul_re, hρH, Complex.one_re,
      smul_eq_mul, smul_eq_mul]
    ring
  have hre : 0 ≤ (ρ * (K * K)).trace.re := (Complex.nonneg_iff.mp hpos).1
  rw [hval] at hre
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact Finset.sum_nonneg fun l _ => sq_nonneg (a l)
  nlinarith [hre, hs0]
