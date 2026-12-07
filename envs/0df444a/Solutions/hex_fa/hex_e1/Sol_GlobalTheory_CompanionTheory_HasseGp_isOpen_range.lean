-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HasseGp.isOpen_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:58:58.809806+00:00
-- url     : https://prove2.me/submissions/f046eb85-71c2-4376-9296-be84ea9854ad

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_d4.hex_f6.Def_GroundTheory_AutomorphicForms_HermitianExistenceSymbol
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticFormIdeleValuesMemNhdsOne
import Definitions.hex_b6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBasisOfIsQuadraticExtension
import Definitions.hex_40.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasseNormGroupProperty
import Theorems.hex_47.hex_2c.Thm_GlobalTheory_CompanionTheory_HasseGp_fin_form
import Theorems.hex_f6.hex_a7.Thm_GlobalTheory_CompanionTheory_HasseGp_inf_form
import Theorems.hex_32.hex_30.Thm_GlobalTheory_QNorm_norm_form_mem_nhds_one
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_6a.hex_62.Thm_GroundTheory_Global_IdeleNorm_mem_range_ideleNorm_of_forall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj



set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HasseGp
open GlobalTheory.QuadSymbol Matrix
open GroundTheory.Automorphic.Reduction (finEval infEval)
open GroundTheory.Global.AdicLiesOver
open AdeleBaseChange SemiLocal
variable {K : Type} [Field K] [NumberField K]
variable (e : Module.Basis (Fin 2) ℚ K) (h0 : e 0 = 1) {δ : ℚ} (h1 : e 1 * e 1 = algebraMap ℚ K δ)
include h0 h1
namespace GlobalTheory.CompanionTheory.HasseGp
theorem _root_.solution (hδ : δ ≠ 0) : IsOpen ((ideleNorm ℚ K).range : Set (IdeleGroup ℚ)) := by
  refine Subgroup.isOpen_of_mem_nhds _
    (Filter.mem_of_superset (GlobalTheory.QNorm.norm_form_mem_nhds_one ℚ δ hδ) fun a ha => ?_)
  obtain ⟨x, y, hxy⟩ := ha
  refine IdeleNorm.mem_range_ideleNorm_of_forall a (fun v => ?_) (fun v => ?_)
  · refine fin_form e h0 h1 v _ (x.2 v) (y.2 v) ?_
    rw [IdeleGroup.coe_finiteProj]
    have := congrArg (finEval v) hxy
    rw [map_sub, map_mul, map_pow, map_pow] at this
    have e2 : finEval v (algebraMap ℚ _ δ) = (δ : Qv v) :=
      eq_ratCast ((finEval v).comp (algebraMap ℚ _)) δ
    rw [e2] at this
    exact this
  · refine inf_form e h0 h1 v _ (x.1 v) (y.1 v) ?_
    rw [IdeleGroup.coe_infiniteProj]
    have := congrArg (infEval v) hxy
    rw [map_sub, map_mul, map_pow, map_pow] at this
    have e2 : infEval v (algebraMap ℚ _ δ) = algebraMap ℚ v.Completion δ := by
      rw [eq_ratCast (algebraMap ℚ v.Completion) δ]
      exact eq_ratCast ((infEval v).comp (algebraMap ℚ _)) δ
    rw [e2] at this
    exact this
end GlobalTheory.CompanionTheory.HasseGp
