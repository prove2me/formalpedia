-- Prove2me | solution 1 for GlobalTheory.WeilVacMove.sqNormIntegralFundamentalDomain_eq_l2Norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:23:41.962227+00:00
-- url     : https://prove2.me/submissions/caa85681-1790-4da9-bd8a-ea008cf1c1c8

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_13.hex_10.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfAeFundamentalDomain
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SqNormIntegralFundamentalDomainEqL2NormSq
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeilVacMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.WeilVacMove
theorem _root_.solution (μ : Measure (WO S T)) (𝓕 : Set (WO S T)) {f : WO S T → ℂ} (hf : Continuous f) :
    nrm2 μ 𝓕 f = (∫⁻ w in 𝓕, ‖f w‖ₑ ^ 2 ∂μ).toReal := by
  have i6 : BorelSpace (WO S T) := ⟨rfl⟩
  unfold nrm2
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun w => sq_nonneg _)
    (hf.norm.pow 2).measurable.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun w => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
end GlobalTheory.WeilVacMove
