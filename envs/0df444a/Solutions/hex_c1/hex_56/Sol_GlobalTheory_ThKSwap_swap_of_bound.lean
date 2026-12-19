-- Prove2me | solution 1 for GlobalTheory.ThKSwap.swap_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T12:53:38.275234+00:00
-- url     : https://prove2.me/submissions/c261ea77-6dc9-47bb-96ea-686df97dfa69

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneEvaluationIntertwinesStatement
import Definitions.hex_d1.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneEvaluationEquivariantStatement
import Definitions.hex_ca.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneEvaluationCharacterTwistStatement
import Definitions.hex_1b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneEvaluationRepresentationStatement
import Definitions.hex_44.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestrictionCharacter
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_be.hex_f7.Thm_GlobalTheory_Cusp_Cocompact_measure_ne_top
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measUA
attribute [local instance] borelUA'
open GlobalTheory GlobalTheory.ThKSwap
namespace GlobalTheory.ThKSwap
theorem _root_.solution {ι G : Type*} [Countable ι] [MeasurableSpace G] (μ : Measure G) (s : Set G) (hs : μ s ≠ ⊤)
    (f : ι → G → ℂ) (hm : ∀ i, AEStronglyMeasurable (f i) (μ.restrict s)) (C : ℝ)
    (hb : ∀ u, Summable (fun i => ‖f i u‖) ∧ ∑' i, ‖f i u‖ ≤ C) :
    Summable (fun i => ∫ u in s, f i u ∂μ) ∧ ∫ u in s, (∑' i, f i u) ∂μ = ∑' i, ∫ u in s, f i u ∂μ := by
  have hfin : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hlin : ∑' i, ∫⁻ u in s, ‖f i u‖ₑ ∂μ ≠ ⊤ := by
    rw [← lintegral_tsum (fun i => (hm i).enorm)]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in s, ENNReal.ofReal C ∂μ) ?_ (lintegral_mono fun u => ?_)
    · rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · simp_rw [← ofReal_norm_eq_enorm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hb u).1]
      exact ENNReal.ofReal_le_ofReal (hb u).2
  refine ⟨?_, integral_tsum hm hlin⟩
  refine Summable.of_norm_bounded (g := fun i => (∫⁻ u in s, ‖f i u‖ₑ ∂μ).toReal) (ENNReal.summable_toReal hlin) fun i => ?_
  refine (norm_integral_le_lintegral_norm _).trans_eq ?_
  simp_rw [ofReal_norm_eq_enorm]
end GlobalTheory.ThKSwap
