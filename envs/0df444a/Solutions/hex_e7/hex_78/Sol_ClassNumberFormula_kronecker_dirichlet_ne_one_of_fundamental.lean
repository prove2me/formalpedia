-- Prove2me | solution 1 for ClassNumberFormula.kronecker_dirichlet_ne_one_of_fundamental
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T13:51:18.197261+00:00
-- url     : https://prove2.me/submissions/2d2f5e47-b7d4-4bbf-a185-6f0347cac19c

import Mathlib.NumberTheory.DirichletCharacter.Basic
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_93.hex_d1.Thm_ClassNumberFormula_conductor_kronecker_eq_natAbs_of_fundamental

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

open ClassNumberFormula DirichletCharacter

private lemma natAbs_ne_one_of_abs_gt_two {d : ℤ} (hd : 2 < |d|) : d.natAbs ≠ 1 := by
  intro h
  -- `natAbs d = 1` ⇒ `d = ±1` ⇒ `|d| = 1`
  have : d = 1 ∨ d = -1 := (Int.natAbs_eq_iff).mp h
  have habs : |d| = 1 := by
    rcases this with rfl | rfl <;> norm_num
  linarith

theorem solution (d : ℤ)
    (hd : 2 < |d|) (hfund : IsFundamentalDiscriminant d)
    (χ : DirichletCharacter ℂ d.natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ)) :
    χ ≠ 1 := by
  haveI : NeZero d.natAbs := ⟨by
    intro h0
    have : d = 0 := Int.natAbs_eq_zero.mp h0
    simp [this] at hd⟩
  intro h1
  have hc1 : conductor χ = 1 := (eq_one_iff_conductor_eq_one (χ := χ)).mp h1
  have hc : conductor χ = d.natAbs :=
    conductor_kronecker_eq_natAbs_of_fundamental d hd hfund χ hχ
  rw [hc] at hc1
  exact natAbs_ne_one_of_abs_gt_two hd hc1
