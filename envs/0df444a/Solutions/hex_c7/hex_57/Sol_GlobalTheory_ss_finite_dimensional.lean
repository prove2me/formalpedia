-- Prove2me | solution 1 for GlobalTheory.ss_finite_dimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:04:27.521338+00:00
-- url     : https://prove2.me/submissions/4a035163-c7af-4e2b-8968-646d5ba00ea8

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_c5.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormProdSignMulDetSubmatrixSubOneLe
import Definitions.hex_21.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupLeOfBoundAtThickPoints
import Definitions.hex_dc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsContinuousGramSchmidt
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_75.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFirstMinimumLowerBoundNearMax
import Theorems.hex_25.hex_9e.Thm_GlobalTheory_CuspNet_exists_firstMinimum_lower_bound_near_max
import Theorems.hex_56.hex_74.Thm_GlobalTheory_CuspNet_exists_finset_rmul_near_one
import Theorems.hex_3d.hex_70.Thm_GlobalTheory_CuspNet_continuousOn_rmul_bOf
import Theorems.hex_d2.hex_d7.Thm_GlobalTheory_NormFactor_pnormInv_holds
import Theorems.hex_53.hex_cd.Thm_GlobalTheory_pnorm_near_half_max
import Theorems.hex_72.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_pnorm_nonneg
import Theorems.hex_1d.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_bOf_mem
import Theorems.hex_84.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_ortho_bOf
import Theorems.hex_f6.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_pnorm_rmul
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
import Theorems.hex_b1.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthogonalFrameDomain_rmul_mem_dom
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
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
open NumberField ReciprocityTheory.ChartRestriction.G.FD Topology
open GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory
theorem _root_.solution (hM2 : MahlerCompactnessCriterion (E := E)) {r : ℕ} (X : DataX E r) (la : Wt X.Ψ r) :
    ∃ N : Finset (Frame X.Ψ r), (∀ y ∈ N, y ∈ X.dom) ∧ ∀ P ∈ X.SS la, ∀ x ∈ X.dom, ∃ y ∈ N, X.pnorm la P x ≤ 4 * X.pnorm la P y := by
  classical
  rcases X.dom.eq_empty_or_nonempty with hdom | ⟨x0, hx0⟩
  · exact ⟨∅, by simp, fun P _ x hx => by simp [hdom] at hx⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨{x0}, by simpa using hx0, fun P _ x _ => ⟨x0, Finset.mem_singleton_self _, ?_⟩⟩
    rw [Subsingleton.elim x x0]
    linarith [BoundedSectionAlgebra.pnorm_nonneg X.toData la P x0]
  obtain ⟨ε, hε, hthick⟩ := CuspNet.exists_firstMinimum_lower_bound_near_max hr X la
  obtain ⟨K, hK, hKd, hKm⟩ := hM2 r X.toData ε hε
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hK'd : (fun x => rmul x (FrameDegreeData.bOf X.toData x)) '' K ⊆ X.dom := by
    rintro _ ⟨x, hx, rfl⟩
    exact OrthogonalFrameDomain.rmul_mem_dom X.toData (hKd hx) (FrameDegreeData.bOf_mem X.toData (hKd hx))
  obtain ⟨N, hN, hnet⟩ := CuspNet.exists_finset_rmul_near_one X.toData
    (hK.image_of_continuousOn ((CuspNet.continuousOn_rmul_bOf X.toData).mono hKd)) hK'd
    (δ := 1 / (1000 * (r : ℝ) ^ 2 * (1 + ∑ τ, ∑ i, |(la τ i : ℝ)|))) (by positivity)
  refine ⟨insert x0 N, fun y hy => ?_, fun P hP x hx => ?_⟩
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hx0
    · exact hK'd (hN y hy)
  by_cases hx' : X.pnorm la P x ≤ 0
  · exact ⟨x0, Finset.mem_insert_self _ _, by linarith [BoundedSectionAlgebra.pnorm_nonneg X.toData la P x0]⟩
  push Not at hx'
  obtain ⟨C, hC⟩ := hP.1.2
  set T : Set ℝ := (fun y => X.pnorm la P y) '' X.dom with hT
  have hbdd : BddAbove T := ⟨C, by rintro _ ⟨y, hy, rfl⟩; exact hC y hy⟩
  have hne : T.Nonempty := ⟨_, x, hx, rfl⟩
  have hle : ∀ y ∈ X.dom, X.pnorm la P y ≤ sSup T := fun y hy => le_csSup hbdd ⟨y, hy, rfl⟩
  have hxS := hle x hx
  have hhalf : sSup T / 2 < sSup T := by linarith
  obtain ⟨_, ⟨z, hz, rfl⟩, hzS⟩ := exists_lt_of_lt_csSup hne hhalf
  have hzS' : sSup T / 2 < X.pnorm la P z := hzS
  obtain ⟨γ, hγ, b, hb, hk⟩ := hKm z hz
    (hthick P hP z hz (fun y hy => by have := hle y hy; linarith) (by linarith))
  have h1 := NormFactor.pnormInv_holds r X.toData la P hP.1.1 γ hγ z hz b hb
  set k := lact γ (rmul z b) with hkdef
  have hkd := hKd hk
  have h2 := FrameDegreeData.pnorm_rmul X.toData la P hP.1.1.2.1 k hkd _ (FrameDegreeData.bOf_mem X.toData hkd)
  obtain ⟨A, hA, hAN⟩ := hnet _ ⟨k, hk, rfl⟩
  have h3 := (pnorm_near_half_max X.toData la P hP.1.1.1 (sSup T) hle _
    (FrameDegreeData.ortho_bOf X.toData hkd) (by rw [h2, h1]; exact hzS'.le) A hA).2
  exact ⟨_, Finset.mem_insert_of_mem hAN, by linarith⟩
end GlobalTheory
