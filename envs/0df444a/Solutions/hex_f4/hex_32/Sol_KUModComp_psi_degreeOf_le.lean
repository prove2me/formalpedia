-- Prove2me | solution 1 for KUModComp.psi_degreeOf_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:11:00.737158+00:00
-- url     : https://prove2.me/submissions/0e116b42-e568-4fcb-8b1f-903813ca8072

import Definitions.hex_cd.hex_13.Def_KUModComp_psi
import Mathlib.Algebra.MvPolynomial.Degrees

set_option autoImplicit false
set_option maxHeartbeats 400000
open MvPolynomial KUModComp

theorem solution {R : Type*} [CommRing R] {m : ℕ} (d₀ ℓ : ℕ) (hd₀ : 2 ≤ d₀)
    (f : MvPolynomial (Fin m) R) :
    (∀ p : Fin m × Fin ℓ, (psi d₀ ℓ f).degreeOf p ≤ d₀ - 1) ∧
      Fintype.card (Fin m × Fin ℓ) = ℓ * m := by
  classical
  have hbase (e : Fin m →₀ ℕ) :
      psi d₀ ℓ (monomial e (1 : R)) = monomial (psiExp d₀ ℓ e) (1 : R) := by
    exact (basisMonomials (Fin m) R).constr_basis R
      (fun e => monomial (psiExp d₀ ℓ e) (1 : R)) e
  have hmono (e : Fin m →₀ ℕ) (a : R) :
      psi d₀ ℓ (monomial e a) = monomial (psiExp d₀ ℓ e) a := by
    calc
      psi d₀ ℓ (monomial e a) = psi d₀ ℓ (a • monomial e (1 : R)) := by
        congr 1
        simp [MvPolynomial.smul_monomial]
      _ = a • psi d₀ ℓ (monomial e (1 : R)) := by rw [map_smul]
      _ = monomial (psiExp d₀ ℓ e) a := by
        rw [hbase]
        simp [MvPolynomial.smul_monomial]
  refine ⟨?_, by simp [Nat.mul_comm]⟩
  intro p
  induction f using MvPolynomial.induction_on' with
  | monomial e a =>
      rw [hmono]
      by_cases ha : a = 0
      · subst a
        simp
      · rw [MvPolynomial.degreeOf_monomial_eq _ _ ha]
        change e p.1 / d₀ ^ (p.2 : ℕ) % d₀ ≤ d₀ - 1
        have hmod := Nat.mod_lt (e p.1 / d₀ ^ (p.2 : ℕ)) (by omega : 0 < d₀)
        omega
  | add f g hf hg =>
      rw [map_add]
      exact (MvPolynomial.degreeOf_add_le p _ _).trans (max_le hf hg)
