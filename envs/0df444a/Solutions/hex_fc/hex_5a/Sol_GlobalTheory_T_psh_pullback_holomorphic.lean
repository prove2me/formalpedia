-- Prove2me | solution 1 for GlobalTheory.T.psh_pullback_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:38:07.7308+00:00
-- url     : https://prove2.me/submissions/9ec5f9ec-d2ae-41ac-bb5f-c5c108b84bbe

import Mathlib
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshPullbackHolomorphic
import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_b9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshPullbackHolomorphicStatement
import Theorems.hex_22.hex_69.Thm_GlobalTheory_PshPull_isPsh_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas d X) (n : ℕ) (Y : Type)
    [TopologicalSpace Y] (B : FinHolAtlas n Y) (μ : Y → X) (hμ : HoloMap B A μ) (P : LocPot X),
    IsPotential A P → IsPsh A P → IsPsh B (P.pullback μ hμ.1) := by
  first | exact @GlobalTheory.PshPull.isPsh_pullback | exact GlobalTheory.PshPull.isPsh_pullback | (intros; apply GlobalTheory.PshPull.isPsh_pullback <;> assumption)
end _root_.GlobalTheory.T
