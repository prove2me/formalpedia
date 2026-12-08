-- Prove2me | solution 1 for GlobalTheory.Petersson.smoothing_mem_bddForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T05:40:18.051732+00:00
-- url     : https://prove2.me/submissions/f4e9bd41-ecde-47d5-90ff-def809f6413e

import Mathlib
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeL2InnerProduct
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_d5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity
import Definitions.hex_4d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSmoothAdelicFunctions
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBddFormsOfWithSmoothings
import Theorems.hex_50.hex_75.Thm_GlobalTheory_Petersson_chart_mem_bddForms
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_63.hex_ec.Thm_GlobalTheory_CuspQuot_continuous_smoothing
import Theorems.hex_24.hex_92.Thm_GlobalTheory_CuspQuot_norm_chart_le
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host Filter Topology
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.Petersson
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {ω : HChar E} {φ ψ F : GA E a → ℂ}
variable (μ : Measure (GA E a)) [μ.IsHaarMeasure]
open GlobalTheory.CuspQuot GlobalTheory.AutGrowth
variable (ν : Measure (Lie E a)) [ν.IsAddHaarMeasure] {α β : Lie E a → ℂ}
namespace GlobalTheory.Petersson
theorem _root_.solution (hα : IsTest (invSet E a) α) (h : φ ∈ bddForms E a ω) :
    smoothing ν α φ ∈ bddForms E a ω := by
  obtain ⟨C, hC⟩ := h.2.2.2
  have hαi : Integrable α ν := hα.1.continuous.integrable_of_hasCompactSupport hα.2.1
  refine ⟨continuous_smoothing ν hα h.1 hC, fun γ g => ?_, fun z g => ?_, ∫ y, ‖α y‖ * C ∂ν, fun g =>
    norm_integral_le_of_norm_le (hαi.norm.mul_const C) (.of_forall fun y => (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (norm_chart_le hC g y) (norm_nonneg _)))⟩
  · exact integral_congr_ae (.of_forall fun y => congrArg (α y * ·) ((chart_mem_bddForms h y).2.1 γ g))
  · refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) (integral_const_mul _ _)
    exact (congrArg (α y * ·) ((chart_mem_bddForms h y).2.2.1 z g)).trans (mul_left_comm _ _ _)
end GlobalTheory.Petersson
