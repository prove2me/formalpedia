-- Prove2me | solution 1 for Formalism.L2.Pj.liftModelSt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:47:30.584285+00:00
-- url     : https://prove2.me/submissions/0e4a6893-7d46-4bfb-8e39-a9f2e1f02687

import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelPf
import Definitions.hex_71.hex_ff.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelHolds
import Theorems.hex_02.hex_67.Thm_P2M_Formalism_L2_Pj_approx_of__51bca97367bd
import Theorems.hex_06.hex_6f.Thm_Formalism_L2_Pj_ball_of
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b7.hex_02.Thm_Formalism_L2_Pj_RGW_hd
import Theorems.hex_fd.hex_f7.Thm_Formalism_L2_Pj_RGW_int
import Theorems.hex_00.hex_08.Thm_Formalism_L2_Pj_SecPt_lift_alg
import Theorems.hex_16.hex_a0.Thm_Formalism_L2_Pj_SecPt_lift_frac
import Theorems.hex_c4.hex_69.Thm_Formalism_L2_Pj_app_of_mem
import Theorems.hex_05.hex_27.Thm_Formalism_L2_Pj_evL_inv
import Theorems.hex_9f.hex_91.Thm_Formalism_L2_Pj_hdL_zero
import Theorems.hex_ae.hex_9f.Thm_Formalism_L2_Pj_hdW_mul
import Theorems.hex_ec.hex_b6.Thm_Formalism_L2_Pj_hd_inv_const
import Theorems.hex_1f.hex_42.Thm_Formalism_L2_Pj_hd_mul_const
import Theorems.hex_19.hex_ee.Thm_Formalism_L2_Pj_inv_app
import Theorems.hex_30.hex_e3.Thm_Formalism_L2_Pj_isUnit_of_lift_ne
import Theorems.hex_a4.hex_bc.Thm_Formalism_L2_Pj_nval_of_ne
import Theorems.hex_a7.hex_a6.Thm_Formalism_L2_Pj_res_ker_of
import Theorems.hex_59.hex_72.Thm_Formalism_L2_Pj_vV_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_47.hex_db.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_emb
import Theorems.hex_eb.hex_47.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_algebraMap
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_60.Thm_P2M_Formalism_L2_Pj_evW___a22b3c58d1a9
import Theorems.hex_c9.hex_95.Thm_P2M_Formalism_L2_Pj_hdW___3d04eb31be56
import Theorems.hex_04.hex_de.Thm_P2M_Formalism_L2_Pj_vV_inv__f842f91cf355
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
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
  {y : PtsG G la → E.Pt' la} (hw : ∀ ζ, FromW ζ (y ζ))
set_option maxHeartbeats 1600000
namespace Formalism.L2.Pj
theorem _root_.solution (G : GlobalFamilyData (xplus X E hM) ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) (hL : LocRingSt G la) :
    LiftModelSt G la := by
  intro y hw g0 T hCM hg0
  obtain ⟨C⟩ := hCM
  obtain ⟨⟨k, p, q, hp, hq, hpc, hqc, hpq⟩, hlift⟩ := hL y hw g0 ⟨C⟩ hg0
  have hfd : FiniteDimensional (Kp (xplus X E hM) la G.N) (OsK (xplus X E hM) la G.w) := by
    have : FiniteDimensional (Kp (xplus X E hM) la G.N) (↥C.A' ⧸ C.JA) := C.fin
    exact LinearEquiv.finiteDimensional C.quotEquiv.toLinearEquiv
  have hred : IsReduced (OsK (xplus X E hM) la G.w) := by
    have : IsReduced (↥C.A' ⧸ C.JA) := C.red
    exact isReduced_of_injective C.quotEquiv.symm.toRingHom C.quotEquiv.symm.injective
  have hQl : ∀ ζ, (hsW hw ζ).lift (algebraMap (Rp (xplus X E hM) la G.N) (Lw (xplus X E hM) la G.w) q) ≠ 0 :=
    fun ζ => by rw [SecPt.lift_alg]; exact (hpq ζ).2.1
  let FP : ↥(Frac0 (xplus X E hM) la G.w) :=
    ⟨frac (xplus X E hM) la G.w k p, (mem_Frac0 _ _ _).2 (frac_mem_Hfr _ _ _ hp)⟩
  let FQ : ↥(Frac0 (xplus X E hM) la G.w) :=
    ⟨frac (xplus X E hM) la G.w k q, (mem_Frac0 _ _ _).2 (frac_mem_Hfr _ _ _ hq)⟩
  have hw0 : ∀ ζ, ((hsW hw ζ).ev (sec (xplus X E hM) la G.w 0))⁻¹ ^ k ≠ 0 :=
    fun ζ => pow_ne_zero _ (inv_ne_zero (hsW hw ζ).s0.ne_zero)
  have hFP0 : ∀ ζ, (hsW hw ζ).lift (FP : Lw (xplus X E hM) la G.w) ≠ 0 := fun ζ => by
    show (hsW hw ζ).lift (frac (xplus X E hM) la G.w k p) ≠ 0
    rw [SecPt.lift_frac]; exact mul_ne_zero (hpq ζ).1 (hw0 ζ)
  have hFQ0 : ∀ ζ, (hsW hw ζ).lift (FQ : Lw (xplus X E hM) la G.w) ≠ 0 := fun ζ => by
    show (hsW hw ζ).lift (frac (xplus X E hM) la G.w k q) ≠ 0
    rw [SecPt.lift_frac]; exact mul_ne_zero (hpq ζ).2.1 (hw0 ζ)
  have hvalF : ∀ ζ, vV (hsW hw ζ).T.V ((hsW hw ζ).lift (FP : Lw (xplus X E hM) la G.w)) +
      vV (hsW hw ζ).T.V ((hsW hw ζ).ev (emb (xplus X E hM) la G.N (X.inc wF g0))) =
      vV (hsW hw ζ).T.V ((hsW hw ζ).lift (FQ : Lw (xplus X E hM) la G.w)) := fun ζ => by
    show vV (hsW hw ζ).T.V ((hsW hw ζ).lift (frac (xplus X E hM) la G.w k p)) + _ =
      vV (hsW hw ζ).T.V ((hsW hw ζ).lift (frac (xplus X E hM) la G.w k q))
    rw [SecPt.lift_frac, SecPt.lift_frac, vV_mul (hpq ζ).1 (hw0 ζ), vV_mul (hpq ζ).2.1 (hw0 ζ)]
    have h := (hpq ζ).2.2
    dsimp only [hsW] at h ⊢
    omega
  have uQ := isUnit_of_lift_ne (hsW hw) hQl
  have uFQ := isUnit_of_lift_ne (hsW hw) hFQ0
  have hv : ιW (hsW hw) (FQ : Lw (xplus X E hM) la G.w) * ↑uFQ.unit⁻¹ = 1 := uFQ.mul_val_inv
  have key : ιW (hsW hw) (algebraMap (Rp (xplus X E hM) la G.N) (Lw (xplus X E hM) la G.w) p) *
      ιW (hsW hw) (FQ : Lw (xplus X E hM) la G.w) = ιW (hsW hw) (FP : Lw (xplus X E hM) la G.w) *
      ιW (hsW hw) (algebraMap (Rp (xplus X E hM) la G.N) (Lw (xplus X E hM) la G.w) q) := by
    rw [← map_mul, ← map_mul]
    congr 1
    show _ * frac (xplus X E hM) la G.w k q = frac (xplus X E hM) la G.w k p * _
    rw [frac_apply, frac_apply]; ring
  have hs_eq : ιW (hsW hw) (FP : Lw (xplus X E hM) la G.w) * ↑uFQ.unit⁻¹ =
      ιW (hsW hw) (algebraMap (Rp (xplus X E hM) la G.N) (Lw (xplus X E hM) la G.w) p) * ↑uQ.unit⁻¹ := by
    calc ιW (hsW hw) (FP : Lw (xplus X E hM) la G.w) * ↑uFQ.unit⁻¹
        = ιW (hsW hw) (FP : Lw (xplus X E hM) la G.w) * ↑uFQ.unit⁻¹ *
            (ιW (hsW hw) (algebraMap (Rp (xplus X E hM) la G.N) (Lw (xplus X E hM) la G.w) q) * ↑uQ.unit⁻¹) := by
          rw [uQ.mul_val_inv, mul_one]
      _ = (ιW (hsW hw) (FP : Lw (xplus X E hM) la G.w) *
            ιW (hsW hw) (algebraMap (Rp (xplus X E hM) la G.N) (Lw (xplus X E hM) la G.w) q)) * ↑uFQ.unit⁻¹ *
            ↑uQ.unit⁻¹ := by ring
      _ = (ιW (hsW hw) (algebraMap (Rp (xplus X E hM) la G.N) (Lw (xplus X E hM) la G.w) p) *
            ιW (hsW hw) (FQ : Lw (xplus X E hM) la G.w)) * ↑uFQ.unit⁻¹ * ↑uQ.unit⁻¹ := by rw [key]
      _ = ιW (hsW hw) (algebraMap (Rp (xplus X E hM) la G.N) (Lw (xplus X E hM) la G.w) p) * ↑uQ.unit⁻¹ *
            (ιW (hsW hw) (FQ : Lw (xplus X E hM) la G.w) * ↑uFQ.unit⁻¹) := by ring
      _ = _ := by rw [hv, mul_one]
  have hsApp : ιW (hsW hw) (FP : Lw (xplus X E hM) la G.w) * ↑uFQ.unit⁻¹ ∈
      appSub (ιW (hsW hw)) (Frac0 (xplus X E hM) la G.w).toSubring (IW hw) :=
    (appSub _ _ _).mul_mem (app_of_mem hw FP) (inv_app hw C FQ hFQ0)
  have hconst : ∀ r : Rp (xplus X E hM) la G.N, (∀ β, β ≠ 0 → hasseRp (xplus X E hM) la G.N β r = 0) →
      ∀ β, β ≠ 0 → hdL (hsW hw) β (ιW (hsW hw) (algebraMap (Rp (xplus X E hM) la G.N) (Lw (xplus X E hM) la G.w) r)) = 0 := by
    intro r hr β hβ
    rw [hdW_ι, show hasse (xplus X E hM) la G.w β (algebraMap (Rp (xplus X E hM) la G.N) (Lw (xplus X E hM) la G.w) r) =
      algebraMap (Rp (xplus X E hM) la G.N) (Lw (xplus X E hM) la G.w) (hasseRp (xplus X E hM) la G.N β r) from
        hasse_algebraMap _ _ _ β r, hr β hβ, map_zero, map_zero]
  refine ⟨{
    Λ := LamL (hsW hw)
    ι := ιW (hsW hw)
    hd := hdL (hsW hw)
    hd_zero := hdL_zero (hsW hw)
    hd_ι := hdW_ι (hsW hw)
    hd_mul := hdW_mul (hsW hw)
    ev := evL (hsW hw)
    ev_ι := evW_ι (hsW hw)
    RG := RGW hw
    RG_hd := RGW_hd hw
    RG_int := fun ζ r hr => RGW_int hw ζ r hr
    e' := (ιW (hsW hw) (FP : Lw (xplus X E hM) la G.w) * ↑uFQ.unit⁻¹) * g0L hw g0
    e'_hd := fun β hβ => by
      rw [hs_eq]
      exact hd_mul_const (hdW_mul _) (hd_mul_const (hdW_mul _) (hconst p hpc)
        (hd_inv_const (hdL_zero _) (hdW_mul _) uQ (hconst q hqc))) (hconst _ fun β hβ => hasseRp_emb _ _ hβ _) β hβ
    e'_int := fun ζ => by
      rw [hs_eq, map_mul, map_mul, evL_inv, evW_ι, evW_ι, evW_ι, SecPt.lift_alg, SecPt.lift_alg, SecPt.lift_alg]
      obtain ⟨h1, h2, h3⟩ := hpq ζ
      have hne : (hsW hw ζ).ev p * ((hsW hw ζ).ev q)⁻¹ * (hsW hw ζ).ev (emb (xplus X E hM) la G.N (X.inc wF g0)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero h1 (inv_ne_zero h2)) (hg0 ζ)
      rw [nval_of_ne hne, vV_mul (mul_ne_zero h1 (inv_ne_zero h2)) (hg0 ζ), vV_mul h1 (inv_ne_zero h2), vV_inv' h2]
      have h4 : vV (hsW hw ζ).T.V ((hsW hw ζ).ev p) + -vV (hsW hw ζ).T.V ((hsW hw ζ).ev q) +
          vV (hsW hw ζ).T.V ((hsW hw ζ).ev (emb (xplus X E hM) la G.N (X.inc wF g0))) = 0 := by
        dsimp only [hsW] at h3 ⊢; omega
      rw [h4]; simp
    res_ker := res_ker_of (hsW hw) hfd hred C hg0
    ball := fun a ha => ball_of hw C FP FQ (fun ζ => ⟨hFP0 ζ, hFQ0 ζ, hvalF ζ⟩) hv hlift a ha
    approx := fun r hr => approx_of' hw g0 hsApp (a0 D j T) hr }⟩
end Formalism.L2.Pj
