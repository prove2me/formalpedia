-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.colZero_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:27:06.636255+00:00
-- url     : https://prove2.me/submissions/0d372199-999a-4c24-b055-741076cdc708

import Mathlib
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_b3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrime
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_b7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StepZeroTwistReferenceTupleEqId
import Theorems.hex_84.hex_a5.Thm_GlobalTheory_Mem_ColAd_eq_zero_of_adFun
import Theorems.hex_2a.hex_08.Thm_GlobalTheory_Mem_Col2_TC_idx_zero_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_bb.hex_03.Thm_GlobalTheory_Mem_Col2_PtExist_exists_isPtOf
import Theorems.hex_34.hex_d3.Thm_GlobalTheory_Mem_ColAd_near_of_isPtOf
import Theorems.hex_f8.hex_f6.Thm_GlobalTheory_Mem_ColAd_valL_rep
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep Matrix
open Formalism.L2.Theta GlobalTheory.Mem.Th Filter Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open GlobalTheory.Mem.ColAd GlobalTheory.Mem.Chr
open GlobalTheory.Mem.Col2.ColIn (zero_succ_ne)
attribute [local instance] starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
variable {I}
variable (h : I.Ok) (l : I.Laws) (Z : Later B (I.cols l)) {θ : InfF (I.rec7 l Z)} (hθ : IsInfFam θ)
namespace GlobalTheory.Mem.Col2.TC
theorem _root_.solution (u : B.Word) : Function.Injective (colZero h l Z hθ u) := by
  refine (injective_iff_map_eq_zero _).2 fun φ h0 => ?_
  have h1 := (adForm_val (D := I.rec7 l Z) θ _ _ _ hθ (h.gram_X 0) (B.sp.X_sig 0) (B.sp.X_def 0 (Nat.zero_le _)) (embAt_eq l Z) (one_mem _) (I.ptLaw_zero u _ 0)
    (src_mem l Z u φ)).symm.trans (congrArg Subtype.val h0)
  have h2 : src l Z u φ = 0 := funext fun c => by
    obtain ⟨b, q⟩ := c
    obtain rfl : b = (l.idx0 I.mu0).some := idx_zero_eq l u _ _ ⟨b, q⟩
    obtain ⟨x, hx⟩ := h.exists_isPtOf u I.mu0 ((I.stp u I.mu0 0).rep ⟨_, q⟩).1.1
    have h3 := eq_zero_of_adFun (D := I.rec7 l Z) θ _ _ hθ (h.gram_X 0) (one_mem _) (I.ptLaw_zero u _ 0) (src_mem l Z u φ) h1 hx.uni
      (near_of_isPtOf hx 0)
    have e : I.ptAt u I.mu0 (zero_succ_ne B.R) _ ((I.stp u I.mu0 0).rep ⟨_, q⟩).1.1 = (I.stp u I.mu0 0).rep ⟨_, q⟩ := by
      have := ((I.stp u I.mu0 0).rep ⟨_, q⟩).2
      rw [ysAt_ys_of_ne I.sel _ _ (zero_succ_ne B.R)] at this
      exact Subtype.ext (Prod.ext rfl (Eq.symm this))
    rw [e] at h3
    exact (valL_rep (src_mem l Z u φ) ⟨_, q⟩).symm.trans h3
  exact (Z.W.eMu u).injective (Subtype.ext (h2.trans (by rw [map_zero]; rfl)))
end GlobalTheory.Mem.Col2.TC
