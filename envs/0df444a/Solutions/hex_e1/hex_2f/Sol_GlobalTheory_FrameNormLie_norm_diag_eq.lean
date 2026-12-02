-- Prove2me | solution 1 for GlobalTheory.FrameNormLie.norm_diag_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:06:30.39904+00:00
-- url     : https://prove2.me/submissions/19172ede-6b66-4907-be26-edfb23d55969

import Mathlib
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_b1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUnifExpUnique
import Definitions.hex_03.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmTypeLetterFrameColumnDictionary
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TriangularFrameMovesPeriodBlockTriangular
import Definitions.hex_ec.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExponentialDerivativeAtZeroIsTangent
import Definitions.hex_a5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtIffIsDerivAt0
import Definitions.hex_6e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0CompLinear
import Definitions.hex_0b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameEqOrthonormalMulTriangular
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqOfImHermFormEq
import Definitions.hex_c0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CabsDiagEqOne
import Theorems.hex_d0.hex_ab.Thm_GlobalTheory_FrameNormLie_Supp_mul
import Theorems.hex_6f.hex_43.Thm_GlobalTheory_FrameNormLie_Supp_mul_diag
import Theorems.hex_3f.hex_47.Thm_GlobalTheory_FrameNormLie_norm_diag_eq_one
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_ab.hex_a9.Thm_GlobalTheory_PerBor_det_of_support
import Theorems.hex_8e.hex_08.Thm_GlobalTheory_PerBor_inv_diag
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_PerBor_inv_support
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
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
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FrameNorm GlobalTheory.Reg
open scoped Matrix
open GlobalTheory GlobalTheory.FrameNormLie
namespace GlobalTheory.FrameNormLie
theorem _root_.solution {n α : Type} [Fintype n] [DecidableEq n] [Fintype α] {t : n → α} {w : n → ℕ}
    (hinj : ∀ j j', t j = t j' → w j = w j' → j = j') {A B : Matrix n n ℂ} (hA : Supp t w A) (hB : Supp t w B)
    (hB1 : ∀ j, ‖B j j‖ = 1) (d : n → ℂ) (hd : ∀ j, d j ≠ 0)
    (h : Aᵀ * (Matrix.diagonal d * A.map (starRingEnd ℂ)) = Bᵀ * (Matrix.diagonal d * B.map (starRingEnd ℂ)))
    (a : n) : ‖A a a‖ = 1 := by
  have hu : IsUnit B.det := by
    rw [PerBor.det_of_support t w hinj B hB, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun j _ => by
      rw [← norm_ne_zero_iff, hB1]; exact one_ne_zero
  have hi : Supp t w B⁻¹ := PerBor.inv_support t w B hu hB
  have h1 := norm_diag_eq_one hinj (hA.mul hi) d hd (by
    have e : B.map (starRingEnd ℂ) * B⁻¹.map (starRingEnd ℂ) = 1 := by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hu]; simp
    have e' : B⁻¹ᵀ * Bᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hu, Matrix.transpose_one]
    calc _ = B⁻¹ᵀ * (Aᵀ * (Matrix.diagonal d * A.map (starRingEnd ℂ))) * B⁻¹.map (starRingEnd ℂ) := by
          rw [Matrix.transpose_mul, Matrix.map_mul]; simp only [Matrix.mul_assoc]
      _ = (B⁻¹ᵀ * Bᵀ) * Matrix.diagonal d * (B.map (starRingEnd ℂ) * B⁻¹.map (starRingEnd ℂ)) := by
          rw [h]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [e, e', Matrix.one_mul, Matrix.mul_one]) a
  rwa [Supp.mul_diag hinj hA hi, PerBor.inv_diag t w hinj B hu hB, norm_mul, norm_inv, hB1, inv_one,
    mul_one] at h1
end GlobalTheory.FrameNormLie
