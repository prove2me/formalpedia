-- Prove2me | solution 1 for GlobalTheory.ThFr.polyDeriv_mul_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:32:48.094723+00:00
-- url     : https://prove2.me/submissions/4cdd6760-b48f-4d8e-bfff-ab226a40cbc3

import Mathlib
import Definitions.hex_1c.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColTorusA
import Definitions.hex_bf.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_L2NormFundamentalDomain
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_48.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_PolyDerivSmulLetter
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Theorems.hex_3c.hex_f7.Thm_GlobalTheory_ThFr_differentiable_polyDeriv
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
import Theorems.hex_0e.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_I2_ct_itD_perm
import Theorems.hex_9d.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_I2_itD_cons
import Theorems.hex_8f.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_I2_itD_differentiable
import Theorems.hex_5f.hex_b0.Thm_ReciprocityTheory_ChartRestriction_G_I2_pdTerm_eq_itD
import Theorems.hex_f8.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_I2_polyDeriv_add
import Theorems.hex_8f.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_I2_polyDeriv_monomial_one
import Theorems.hex_5b.hex_6b.Thm_ReciprocityTheory_ChartRestriction_G_I2_polyDeriv_smul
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



set_option autoImplicit false
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory GlobalTheory.ThFr
variable {σ W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {F : W → ℂ}
namespace GlobalTheory.ThFr
theorem _root_.solution (hF : ContDiff ℂ (⊤ : ℕ∞) F) (P : MvPolynomial σ ℂ) (u : σ → W) (l : σ)
    (x : W) : polyDeriv (P * X l) u F x = fderiv ℂ (fun y => polyDeriv P u F y) x (u l) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    have h (m : σ →₀ ℕ) : (monomial m c : MvPolynomial σ ℂ) = c • monomial m 1 := by
      simp [smul_monomial]
    rw [X, monomial_mul, mul_one, h, h]
    simp only [polyDeriv_smul, polyDeriv_monomial_one, pdTerm_eq_itD]
    rw [fderiv_const_mul (itD_differentiable hF _ x), ContinuousLinearMap.smul_apply, smul_eq_mul,
      ← itD_cons hF, ← List.map_cons]
    refine congrArg _ (congrFun (ct_itD_perm hF (List.Perm.map u ?_)) x)
    rw [← Multiset.coe_eq_coe, ← Multiset.cons_coe, Multiset.coe_toList, Multiset.coe_toList,
      map_add, Finsupp.toMultiset_single, one_nsmul, add_comm, Multiset.singleton_add]
  | add P Q hP hQ =>
    simp only [add_mul, polyDeriv_add, hP, hQ]
    rw [fderiv_fun_add (differentiable_polyDeriv hF P u x) (differentiable_polyDeriv hF Q u x),
      ContinuousLinearMap.add_apply]
end GlobalTheory.ThFr
