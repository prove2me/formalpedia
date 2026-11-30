-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Cpt.continuous_sizeA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:31:49.034334+00:00
-- url     : https://prove2.me/submissions/42f8ac14-c654-4ea7-b868-63246ccedcc9

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_8e.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleCompactSets
import Theorems.hex_c1.hex_13.Thm_GlobalTheory_CompanionTheory_SW_Cpt_continuous_fstA
import Theorems.hex_98.hex_6e.Thm_GlobalTheory_CompanionTheory_SW_Cpt_continuous_coord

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Cpt
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SW.Cpt
theorem _root_.solution {d n M : ℕ} :
    Continuous (sizeA : (Fin n → Fin M → Fin d → AF F) → ℝ) := by
  unfold sizeA
  refine continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun v _ => ?_
  exact (((continuous_apply v).comp (continuous_fstA.comp
    (continuous_coord a i k)))).norm
end GlobalTheory.CompanionTheory.SW.Cpt
