-- Prove2me | solution 1 for GlobalTheory.FiniteNet.norm_hermC_le_of_ortho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:08:08.415257+00:00
-- url     : https://prove2.me/submissions/03cb283c-3adb-40a3-8817-7bf9254f76fb

import Mathlib
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_c5.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormProdSignMulDetSubmatrixSubOneLe
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetMeetingFibres
import Definitions.hex_90.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstRaisingMemEquivariant
import Definitions.hex_26.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNetOfThickPoints
import Theorems.hex_5a.hex_35.Thm_GlobalTheory_FrameNet_det_ne_zero_of_ortho
import Theorems.hex_93.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_mulVec_eq_sum_col
import Theorems.hex_7a.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_smul_left
import Theorems.hex_b0.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_smul_right
import Theorems.hex_7d.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_FD_GramDeterminantReal_hermC_smul_left
import Theorems.hex_93.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_FD_GramDeterminantReal_hermC_smul_right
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
import Theorems.hex_ea.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_smul_left
import Theorems.hex_29.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_smul_right
import Theorems.hex_c6.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_sum_left
import Theorems.hex_3e.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_sum_right
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_b6.hex_1c.Thm_UnipMove_GraphH_maj_ortho
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open Matrix hiding gram
open scoped ComplexConjugate
open GlobalTheory
open GlobalTheory.FiniteNet
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.FiniteNet
theorem _root_.solution (X : Data E r) {x : Frame X.Ψ r} (hx : X.IsOrtho x) (τ : X.Ψ)
    (u v : Fin r → ℂ) : ‖hermC τ.1 X.Gm u v‖ ≤ (X.maj x τ u + X.maj x τ v) / 2 := by
  have hd := Ne.isUnit (FrameNet.det_ne_zero_of_ortho X hx τ)
  have hsurj : ∀ u : Fin r → ℂ, ∃ c, u = mat x τ *ᵥ c := fun u =>
    ⟨(mat x τ)⁻¹ *ᵥ u, by rw [mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]⟩
  obtain ⟨c, rfl⟩ := hsurj u
  obtain ⟨d, rfl⟩ := hsurj v
  rw [UnipMove.GraphH.maj_ortho X hx, UnipMove.GraphH.maj_ortho X hx]
  have hg : ∀ i b, hermC τ.1 X.Gm (ReciprocityTheory.ChartRestriction.G.FD.col (mat x τ) i)
      (ReciprocityTheory.ChartRestriction.G.FD.col (mat x τ) b) =
      if i = b then ((sgn X.p0 (i : ℕ) : ℝ) : ℂ) else 0 := by
    intro i b
    have := congrFun (congrFun (hx τ) i) b
    simpa [gram, Matrix.diagonal_apply] using this
  have h1 : hermC τ.1 X.Gm (mat x τ *ᵥ c) (mat x τ *ᵥ d) =
      ∑ i, c i * (conj (d i) * ((sgn X.p0 (i : ℕ) : ℝ) : ℂ)) := by
    rw [Data.mulVec_eq_sum_col _ c, Data.mulVec_eq_sum_col _ d, hermC_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hermC_smul_left, hermC_sum_right]
    simp_rw [hermC_smul_right, hg, mul_ite, mul_zero]
    simp
  rw [h1]
  change _ ≤ (∑ i, ‖c i‖ ^ 2 + ∑ i, ‖d i‖ ^ 2) / 2
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hs : ‖((sgn X.p0 (i : ℕ) : ℝ) : ℂ)‖ = 1 := by
    unfold sgn
    split_ifs <;> simp
  rw [norm_mul, norm_mul, hs, Complex.norm_conj]
  nlinarith [sq_nonneg (‖c i‖ - ‖d i‖)]
end GlobalTheory.FiniteNet
