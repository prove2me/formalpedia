-- Prove2me | solution 4 for DiazModulus.diaz_of_exp_real
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T11:49:41.421924+00:00
-- url     : https://prove2.me/submissions/e3bf2e4b-41b2-4255-803a-5d46e929ce17
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_38.hex_06.Def_DiazModulus
import Theorems.hex_b1.hex_43.Thm_DiazModulus_diaz_of_schanuel
import Theorems.hex_da.hex_0a.Thm_OAI_NumberTheory_Transcendence_schanuel

open Complex ComplexConjugate in
theorem solution :
    ∀ u : ℂ, u ≠ 0 → IsAlgebraic ℚ ((‖u‖ : ℝ) : ℂ) → (Complex.exp u).im = 0 →
      Transcendental ℚ (Complex.exp u) := by
  intro u hu ha
  intros
  exact (DiazModulus.diaz_of_schanuel (fun n x hx => OAI.NumberTheory.Transcendence.schanuel n x hx)) u hu ha
