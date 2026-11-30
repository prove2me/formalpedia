-- Prove2me | solution 1 for GlobalTheory.FlatTopPower.flatForm_wedgePow_succ_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:37:03.423727+00:00
-- url     : https://prove2.me/submissions/9866d27c-4ac1-4279-a51f-fe1bc6a60678

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormWedgePowerVanishes
import Theorems.hex_50.hex_13.Thm_GlobalTheory_FlatTopPower_wedgePow_comp
import Theorems.hex_fc.hex_ca.Thm_GlobalTheory_FlatTopPower_wedgePow_succ_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatTopPower
variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
namespace GlobalTheory.FlatTopPower
theorem _root_.solution :
    ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ},
      IsPeriodMap B τ → ∀ P ∈ cov B g, ∀ v, wedgePow (om0 τ P) (g + 1) v = 0 := by
  intro g E _ _ _ B τ _ P _ v
  rw [om0, wedgePow_comp]
  exact wedgePow_succ_eq_zero _ _
end GlobalTheory.FlatTopPower
