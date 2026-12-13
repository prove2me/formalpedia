-- Prove2me | solution 1 for OneWayFunctions.inversionProbability_le_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T03:02:32.671126+00:00
-- url     : https://prove2.me/submissions/a060685e-175e-4518-b461-8ab23f602ba6

import Mathlib
import Definitions.hex_c4.hex_27.Def_OWF_Defs
open OneWayFunctions
theorem solution (f : List Bool → List Bool)
    (invert : ℕ × List Bool × List Bool → List Bool) (n coins : ℕ) :
    inversionProbability f invert n coins ≤ 1 := by
  classical
  unfold inversionProbability
  rw [div_le_one (by positivity)]
  calc _ ≤ ((Finset.univ : Finset ((Fin n → Bool) × (Fin coins → Bool))).card : ℚ) := by
        exact_mod_cast Finset.card_filter_le _ _
    _ = _ := by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, pow_add]

