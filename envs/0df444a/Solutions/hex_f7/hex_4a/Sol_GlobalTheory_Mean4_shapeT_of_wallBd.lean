-- Prove2me | solution 1 for GlobalTheory.Mean4.shapeT_of_wallBd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:45:36.35613+00:00
-- url     : https://prove2.me/submissions/84e746d3-8e29-443f-a6e3-2e280cf5572c

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_60.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormOfFunctional
import Definitions.hex_d0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproximationByDiscriminantMultipleStatement
import Definitions.hex_db.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeOfAntisymmetricFamily
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_37.hex_72.Thm_GlobalTheory_FlagPoly_exists_form_of_functional
import Theorems.hex_87.hex_4a.Thm_GlobalTheory_T_approximation_by_discriminant_multiple
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4
namespace GlobalTheory.Mean4
theorem _root_.solution (D : D7) (Y : ShimX D.what₂.Tau) (Φ : ℝ → Fn Y) (hh : Fn Y) (hvol : 0 < Y.vol)
    (hanti : Antisym Φ hh) (hfl : FlagHt D.what₂.Tau Y.N hh) (hw : WallBd Φ) : ShapeT Φ hh := by
  obtain ⟨C, B₁, hC⟩ := hw
  obtain ⟨C', hC', hB⟩ := GlobalTheory.T.approximation_by_discriminant_multiple D.what₂.Tau Y.N Y.j Y.j_pos Y.j_lt
  obtain ⟨h, hh1, hh2⟩ := GlobalTheory.FlagPoly.exists_form_of_functional D.what₂.Tau Y.N (dimFl D.what₂.Tau Y.N + 1) hh
  refine ⟨C' * max C 0, max B₁ 2, fun B hBB => ?_⟩
  have hB1 : B₁ ≤ B := le_trans (le_max_left _ _) hBB
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast le_trans (le_max_right _ _) hBB
  obtain ⟨P, hP1, hP2⟩ := GlobalTheory.FlagPoly.exists_form_of_functional D.what₂.Tau Y.N (dimFl D.what₂.Tau Y.N + 1) (Φ B)
  have hlog : 0 ≤ Real.log B / B := div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have hev : ∀ u : Wt Y, ev u (P - MvPolynomial.C Y.vol * h) = atWt Y (Φ B) u - Y.vol * atWt Y hh u := by
    intro u
    have h1 := hP2 u
    have h2 := hh2 u
    simp only [ev] at h1 h2 ⊢
    rw [map_sub, map_mul, eval_C, h1, h2]
    rfl
  have hA : AntiL Y.j (P - MvPolynomial.C Y.vol * h) := by
    intro τ a b hab hbj
    apply MvPolynomial.funext
    intro x
    have h1 := hanti B hB2 τ a b hab hbj (fun σ i => x (σ, i))
    rw [← hev, ← hev] at h1
    rw [eval_rename, map_neg]
    exact h1
  obtain ⟨al, be, E, hE1, hE2, hE3⟩ := hB P h Y.vol (max C 0 * (Real.log B / B)) hvol
    (mul_nonneg (le_max_right _ _) hlog) hP1 hh1 hA
    (fun τ lam hd hg => by rw [hh2]; exact hfl.1 Y.j τ lam Y.j_pos Y.j_lt hd hg)
    (fun τ lam hl => by
      rw [hP2]
      refine (hC B hB1 τ lam hl).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hlog)
  refine ⟨al, be, E, hE1, ?_, fun u => ?_⟩
  · rw [mul_div_assoc, mul_assoc]
    exact hE2
  · have := hE3 u
    rw [hP2, hh2] at this
    exact this
end GlobalTheory.Mean4
