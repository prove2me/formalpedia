-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.l0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:00:17.069613+00:00
-- url     : https://prove2.me/submissions/9a03845e-7be4-4255-aa8b-f9a2605ff08b

import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_62.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOfTrivialInteger
import Theorems.hex_81.hex_d0.Thm_GlobalTheory_CompanionTheory_JSBound_continuous_of_trivial_integer
import Theorems.hex_b2.hex_46.Thm_GlobalTheory_CompanionTheory_JSBound_isOpen_lat
import Theorems.hex_73.hex_76.Thm_GlobalTheory_CompanionTheory_JSBound_isCompact_lat
import Theorems.hex_e9.hex_bc.Thm_GlobalTheory_CompanionTheory_JSBound_lat_measure_pos
import Theorems.hex_a2.hex_8d.Thm_GlobalTheory_CompanionTheory_JSBound_setIntegral_image_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.JacquetShalikaLocal
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel NNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]
namespace GlobalTheory.CompanionTheory.JSBound
theorem _root_.solution : L0 := by
  intro F _ _ _ _ _ _ μ _ ψ hψ
  refine ⟨continuous_of_trivial_integer hψ.1, fun m => ⟨fun M => ?_, fun g A f _ => ?_⟩⟩
  · exact ⟨isCompact_lat m M, isOpen_lat m M, (isOpen_lat m M).measurableSet, lat_measure_pos μ m M⟩
  · exact setIntegral_image_mulVec μ g A f
end GlobalTheory.CompanionTheory.JSBound
