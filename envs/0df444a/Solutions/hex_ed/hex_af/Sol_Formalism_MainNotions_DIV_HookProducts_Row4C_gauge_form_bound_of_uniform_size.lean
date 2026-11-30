-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.Row4C.gauge_form_bound_of_uniform_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:16:23.24562+00:00
-- url     : https://prove2.me/submissions/6e5fdf65-1ee3-440e-91f4-56a2c285a915

import Definitions.hex_38.hex_bf.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LwPNonneg
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_79.hex_ba.Def_Formalism_SharpRestriction_Divisibility_HookProducts_GaugeFormBoundOfUniformSize
import Theorems.hex_92.hex_fe.Thm_Formalism_MainNotions_DIV_HookProducts_Row4C_negEe_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_cd.hex_8a.Thm_Formalism_MainNotions_DIV_HookProducts_HookProductWeightBounds_fo_pow
import Theorems.hex_c1.hex_54.Thm_Formalism_MainNotions_DIV_HookProducts_Row4_ga_pow
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_5e.hex_fb.Thm_Formalism_MainNotions_DIV_Proofs_const_rank_base_le_poly_fourth
import Theorems.hex_9a.hex_00.Thm_Formalism_MainNotions_DIV_Proofs_szPol_le_rpow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.Row4C
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Proofs.HHParts
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.DIV.HookProducts.Row4C
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (c2 : Formalism.MainNotions.LocalQuadraticParts.ComplementTwoFamily Fm) :
    ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ (i : Fm.Ix x) u,
      (Fm.L x i).Ga + (Fm.L x i).Fo - (Fm.L x i).Ee u ≤ (Fm.L x i).sc.x ^ EcHH Fm.cOut * (Fm.L x i).sc.b := by
  obtain ⟨C, xa, hC⟩ := c2
  obtain ⟨xg, hg⟩ := Formalism.MainNotions.DIV.HookProducts.Row4.ga_pow Fm
  obtain ⟨xf, hf⟩ := Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds.fo_pow Fm
  refine ⟨max (max xa xg) (max (max xf 9) (2 + |C|)), fun x hx hx1 i u => ?_⟩
  have hxa : xa ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx)
  have hxg : xg ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
  have hxf : xf ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx))
  have hx9 : 9 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx))
  have hxC : 2 + |C| ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
  have hLx : (Fm.L x i).sc.x = x := Fm.L_x x i hx1
  have hEe := negEe_le C (hC x hxa i) u
  have hB := Formalism.MainNotions.DIV.Proofs.const_rank_base_le_poly_fourth (D := Fm.D x i) (L := Fm.L x i) C
  have hS := Formalism.MainNotions.DIV.Proofs.szPol_le_rpow (Fm.sizes x hx1 i) (by rw [hLx]; exact hx9)
  rw [Fm.Ct_eq, hLx] at hS
  have hS1 := one_le_szPol (L := Fm.L x i)
  have hGa := hg x hxg hx1 i
  have hFo := hf x hxf hx1 i
  rw [hLx]
  unfold EcHH
  simp only [Formalism.MainNotions.FamP.cOut, List.headD_cons]
  set M := max Fm.Ct 5 + 3 with hM
  have hM0 : 0 ≤ M := by have := le_max_right Fm.Ct 5; linarith
  have hb : 0 ≤ (Fm.L x i).sc.b := (Real.exp_pos _).le
  have hx0 : 0 < x := by linarith
  have hx1' : 1 ≤ x := by linarith
  have hS4 : Formalism.MainNotions.DIV.Proofs.szPol (Fm.L x i) ^ 4 ≤ x ^ (4 * M) := by
    have e : (x ^ M) ^ (4 : ℕ) = x ^ (4 * M) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      congr 1; push_cast; ring
    rw [← e]
    exact pow_le_pow_left₀ (by linarith) hS 4
  have A1 : x ^ (4 * M + 1) ≤ x ^ (9 * M + 1) := Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
  have A2 : x ^ (4 * M) ≤ x ^ (9 * M + 1) := Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
  have e2 : x ^ (9 * M + 2) = x ^ (9 * M + 1) * x := by
    rw [show 9 * M + 2 = (9 * M + 1) + 1 by ring, Real.rpow_add hx0, Real.rpow_one]
  rw [e2]
  set P := x ^ (9 * M + 1) with hP
  have hP0 : 0 ≤ P := (Real.rpow_pos_of_pos hx0 _).le
  have hPb : 0 ≤ P * (Fm.L x i).sc.b := mul_nonneg hP0 hb
  have t1 : (Fm.L x i).Ga ≤ P * (Fm.L x i).sc.b := hGa.trans (mul_le_mul_of_nonneg_right A1 hb)
  have t3 : -((Fm.L x i).Ee u) ≤ |C| * (P * (Fm.L x i).sc.b) := by
    have h4 : Formalism.MainNotions.DIV.Proofs.szPol (Fm.L x i) ^ 4 ≤ P := hS4.trans A2
    have h5 : |C| * Formalism.MainNotions.DIV.Proofs.szPol (Fm.L x i) ^ 4 * (Fm.L x i).sc.b ≤ |C| * (P * (Fm.L x i).sc.b) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hb) (abs_nonneg C)
    linarith
  have h := mul_le_mul_of_nonneg_right hxC hPb
  linarith [t1, hFo, t3, h]
end Formalism.MainNotions.DIV.HookProducts.Row4C
