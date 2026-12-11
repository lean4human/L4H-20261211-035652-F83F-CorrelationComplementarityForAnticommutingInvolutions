import Mathlib

open Matrix
open scoped ComplexOrder

-- Correlation complementarity (Lemma 2 of the note): pairwise anticommuting
-- Hermitian involutions Q_1, ..., Q_r on a finite-dimensional Hilbert space ℂ^d,
-- and any density matrix ρ (ρ ≥ 0, Tr ρ = 1), satisfy Σ_ℓ Tr(ρ Q_ℓ)^2 ≤ 1.
-- Tr(ρ Q_ℓ) is real for Hermitian Q_ℓ, so taking the real part is faithful.
def wishpool_target_prop : Prop :=
  ∀ (d : Type) [Fintype d] [DecidableEq d] (r : ℕ) (Q : Fin r → Matrix d d ℂ)
    (ρ : Matrix d d ℂ),
    (∀ l, (Q l).IsHermitian) →
    (∀ l, Q l * Q l = 1) →
    (∀ l m, l ≠ m → Q l * Q m = -(Q m * Q l)) →
    ρ.PosSemidef → ρ.trace = 1 →
    ∑ l, ((ρ * Q l).trace.re) ^ 2 ≤ 1
