-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.exists_swept_support_denominator_of_degree
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T09:34:39.012388+00:00
-- url     : https://prove2.me/submissions/27463728-c92c-4177-97c8-b9d1936a3302

import Definitions.hex_c7.hex_8c.Def_HodgeComputerFourPlusTwoRationalCurrent
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Eval

set_option autoImplicit false
noncomputable section

open HodgeComputer.FourPlusTwoResidual
open MvPolynomial

private lemma eval0_affineCore :
    eval (fun _ : Fin 3 => (0 : ℂ)) affineCore = 1 := by
  simp [affineCore]

private lemma eval_e0_affineCore_ne_one :
    eval (fun i : Fin 3 => if i = 0 then (1 : ℂ) else 0) affineCore ≠ 1 := by
  simp [affineCore]
  norm_num

private lemma eval0_monomial_of_ne_zero {m : Fin 3 →₀ ℕ} {u : ℂ} (hm : m ≠ 0) :
    eval (fun _ : Fin 3 => (0 : ℂ)) (monomial m u) = 0 := by
  rw [eval_monomial]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm
  have : (∏ j, (0 : ℂ) ^ m j) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact zero_pow hi
  simp [this]

private lemma affineCore_not_dvd_X0_pow361 :
    ¬(affineCore ∣ (X 0 : MvPolynomial (Fin 3) ℂ) ^ 361) := by
  intro h
  have hx : (X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) ^ 361 =
      monomial (Finsupp.single 0 361) (1 : ℂ) := by
    simp [X_pow_eq_monomial]
  rw [hx] at h
  rcases (dvd_monomial_one_iff_exists (R := ℂ) (p := affineCore)
      (n := Finsupp.single (0 : Fin 3) 361)).mp h with ⟨m, u, _hm, hu, heq⟩
  by_cases hm : m = 0
  · subst hm
    have : u = 1 := by
      have h1 := eval0_affineCore
      have : eval (fun _ : Fin 3 => (0 : ℂ)) (monomial (0 : Fin 3 →₀ ℕ) u) = u := by
        simp [eval_monomial]
      simpa [heq, this] using h1
    have : eval (fun i : Fin 3 => if i = 0 then (1 : ℂ) else 0) affineCore = 1 := by
      simp [heq, this, eval_monomial]
    exact eval_e0_affineCore_ne_one this
  · have : eval (fun _ : Fin 3 => (0 : ℂ)) affineCore = 0 := by
      rw [heq]; exact eval0_monomial_of_ne_zero hm
    exact zero_ne_one (this.symm.trans eval0_affineCore)

theorem solution :
    ∃ (B : MvPolynomial (Fin 3) ℂ),
      B ≠ 0 ∧
        ¬(affineCore ∣ B) ∧
          361 ≤ totalDegree B := by
  refine ⟨X 0 ^ 361, pow_ne_zero 361 (X_ne_zero _), affineCore_not_dvd_X0_pow361, ?_⟩
  have : totalDegree ((X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) ^ 361) = 361 :=
    totalDegree_X_pow (R := ℂ) (0 : Fin 3) 361
  exact this.symm.le
