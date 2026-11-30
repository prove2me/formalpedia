-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.AfBox.exists_offS_compS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:03:48.100391+00:00
-- url     : https://prove2.me/submissions/4e045796-bd20-4a11-910d-dda4a5299153

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Definitions.hex_51.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarPiRestrictedProduct
import Theorems.hex_ea.hex_57.Thm_GlobalTheory_CompanionTheory_SW_AfBox_evalV_liftS_of_mem
import Theorems.hex_70.hex_08.Thm_GlobalTheory_CompanionTheory_SW_AfBox_evalV_liftS_of_notMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.AfBox
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.AfBox
theorem _root_.solution (ι : Type) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (t : ∀ v : S, ι → Fv F v.1) : ∃ h ∈ offS (F := F) ι S, compS ι S h = t := by
  refine ⟨fun i => liftS fun v => t v i, fun v hv i => ?_, ?_⟩
  · rw [evalV_liftS_of_notMem _ hv]
    exact zero_mem (v.adicCompletionIntegers F)
  · funext v i
    exact evalV_liftS_of_mem (fun v => t v i) v
end GlobalTheory.CompanionTheory.SW.AfBox
