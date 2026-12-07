-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinUnfold.continuous_Dt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:55.83495+00:00
-- url     : https://prove2.me/submissions/36c1fd92-c8d7-447c-9f94-09c0c61b12f5

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_62.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralUnfolded
import Theorems.hex_e4.hex_d2.Thm_GroundTheory_Global_IdeleClassGroup_continuous_ideleModule
import Theorems.hex_90.hex_56.Thm_GroundTheory_Global_IdeleGroup_continuous_ideleModule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
namespace GlobalTheory.CompanionTheory.RankinUnfold
open Ad3 Ad3.R
private theorem continuous_det_lemma : Continuous (fun g : G2 => (GeneralLinearGroup.det g : Jd)) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · show Continuous (fun g : G2 => ((g : Matrix (Fin 2) (Fin 2) 𝔸[ℚ])).det)
    exact Units.continuous_val.matrix_det
  · show Continuous (fun g : G2 => (((g⁻¹ : G2) : Matrix (Fin 2) (Fin 2) 𝔸[ℚ])).det)
    exact (Units.continuous_val.comp continuous_inv).matrix_det
end GlobalTheory.CompanionTheory.RankinUnfold
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinUnfold
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RankinUnfold
theorem _root_.solution : Continuous Dt := by
  unfold Dt md
  exact continuous_subtype_val.comp (IdeleGroup.continuous_ideleModule.comp continuous_det_lemma)
end GlobalTheory.CompanionTheory.RankinUnfold
