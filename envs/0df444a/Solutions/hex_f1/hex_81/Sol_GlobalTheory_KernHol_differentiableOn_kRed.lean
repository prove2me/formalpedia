-- Prove2me | solution 1 for GlobalTheory.KernHol.differentiableOn_kRed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:07:25.966166+00:00
-- url     : https://prove2.me/submissions/ca532de9-c7a0-4533-9fb8-254a6ce9face

import Mathlib
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighest
import Theorems.hex_c2.hex_58.Thm_GlobalTheory_CanTh_differentiableOn_prod_fun
import Theorems.hex_2c.hex_61.Thm_GlobalTheory_RiemannRel_differentiableOn_det
import Theorems.hex_46.hex_ed.Thm_GlobalTheory_RiemannRel_differentiableOn_left_inverse
import Theorems.hex_e8.hex_04.Thm_GlobalTheory_SW_dblZ_mem_Hn
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.KernHol
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} (X : Data E r)
  (hr : X.p0 + q0 = r) (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.KernHol
theorem _root_.solution {x₂ : Frame X.Ψ r} (h₂ : x₂ ∈ X.dom) :
    DifferentiableOn ℂ (fun p : (Frame X.Ψ r × (Fin n → Fin g → ℂ)) × (Fin n → Fin g → ℂ) =>
      kRed X idx p.1.1 x₂ p.1.2 p.2) ((X.dom ×ˢ Set.univ) ×ˢ Set.univ) := by
  have hent (τ a c) : DifferentiableOn ℂ (fun x : Frame X.Ψ r => mat x τ a c) X.dom := by
    change DifferentiableOn ℂ (fun x : Frame X.Ψ r => x τ a c) _
    fun_prop
  have hL (τ a c) : DifferentiableOn ℂ (fun x => aLin X x x₂ τ a c) X.dom := by
    simp only [aLin, of_apply]
    split_ifs
    · exact differentiableOn_const _
    · exact RiemannRel.differentiableOn_left_inverse (fun x => mat x τ) (fun x => (mat x τ)⁻¹)
        (hent τ) (fun x hx => nonsing_inv_mul _ (hx τ).1.isUnit) a c
  have hA (τ a c) : DifferentiableOn ℂ (fun x => aAnti X x x₂ τ a c) X.dom := by
    simp only [aAnti, of_apply]
    split_ifs
    · fun_prop
    · exact differentiableOn_const _
  have hd (x) (hx : x ∈ X.dom) := (GlobalTheory.SW.dblZ_mem_Hn E r X x hx x₂ h₂).2.2
  have lift {f : Frame X.Ψ r → ℂ} (hf : DifferentiableOn ℂ f X.dom) : DifferentiableOn ℂ
      (fun p : (Frame X.Ψ r × (Fin n → Fin g → ℂ)) × (Fin n → Fin g → ℂ) => f p.1.1)
      ((X.dom ×ˢ Set.univ) ×ˢ Set.univ) :=
    hf.comp (f := fun p : (Frame X.Ψ r × (Fin n → Fin g → ℂ)) × (Fin n → Fin g → ℂ) => p.1.1)
      (by fun_prop) fun _ hp => hp.1.1
  refine CanTh.differentiableOn_prod_fun _ fun τ _ => DifferentiableOn.mul (lift
    (f := fun x => (((aLin X x x₂ τ).det * (aAnti X x x₂ τ).det) ^ (n / 2))⁻¹) ?_) ?_
  · exact (((RiemannRel.differentiableOn_det _ (hL τ)).mul
      (RiemannRel.differentiableOn_det _ (hA τ))).pow _).inv fun x hx =>
        pow_ne_zero _ (mul_ne_zero (hd x hx τ).1 (hd x hx τ).2.1)
  · have iL := fun a c => lift (RiemannRel.differentiableOn_left_inverse (fun x => aLin X x x₂ τ)
      (fun x => (aLin X x x₂ τ)⁻¹) (hL τ) (fun x hx => nonsing_inv_mul _ (hd x hx τ).1.isUnit) a c)
    have iA := fun a c => lift (RiemannRel.differentiableOn_left_inverse (fun x => aAnti X x x₂ τ)
      (fun x => (aAnti X x x₂ τ)⁻¹) (hA τ)
      (fun x hx => nonsing_inv_mul _ (hd x hx τ).2.1.isUnit) a c)
    refine (DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun k _ => ?_) _).cexp
    simp only [dotProduct, mulVec]
    refine DifferentiableOn.fun_sum fun a _ => DifferentiableOn.mul
      (DifferentiableOn.fun_sum fun b _ => (iL a b).mul ?_)
      (DifferentiableOn.fun_sum fun b _ => DifferentiableOn.const_mul
        (DifferentiableOn.fun_sum fun c _ => (iA b c).mul ?_) _)
    · simp only [mix]
      split_ifs <;> fun_prop
    · simp only [mix, Pi.neg_apply]
      split_ifs <;> fun_prop
end GlobalTheory.KernHol
