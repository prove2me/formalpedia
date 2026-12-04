-- Prove2me | solution 1 for GlobalTheory.T.gelfand_invariant_commute_of_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:32:17.295648+00:00
-- url     : https://prove2.me/submissions/7519d041-6e8f-4211-ba00-efb4456f7f58

import Mathlib
import Definitions.hex_52.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandInvariantCommuteOfCommute
import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_11.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandInvariantCommuteOfCommuteStatement
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_81.hex_c1.Thm_GlobalTheory_CompanionTheory_ModelS_gelA_commute_of_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (E : Fin n → Fin n → Module.End ℂ V) (T : Module.End ℂ V), (∀ a b, T * E a b = E a b * T) → ∀ m : ℕ, gelA E m * T = T * gelA E m := by
  first | exact @GlobalTheory.CompanionTheory.ModelS.gelA_commute_of_units | exact GlobalTheory.CompanionTheory.ModelS.gelA_commute_of_units | (intros; apply GlobalTheory.CompanionTheory.ModelS.gelA_commute_of_units <;> assumption)
end _root_.GlobalTheory.T
