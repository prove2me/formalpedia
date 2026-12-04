-- Prove2me | solution 1 for Formalism.L2.Pj.i2iAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:32:56.652659+00:00
-- url     : https://prove2.me/submissions/de3e1b4a-6b48-4988-9586-e7f2f9da6300

import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_bf.hex_bc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaValC
import Definitions.hex_67.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtPf
import Definitions.hex_bd.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtDataPf
import Definitions.hex_a0.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ContDiffAtOfDiff
import Definitions.hex_f1.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsBlockProd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ae.hex_19.Thm_Formalism_L2_Pj_I2FramePointLemmas_contDiffAt_of_diff
import Theorems.hex_f9.hex_24.Thm_Formalism_L2_Pj_I2FramePointLemmas_isPi_nat
import Theorems.hex_4e.hex_9f.Thm_Formalism_L2_Pj_I2FramePointLemmas_jbound_pos
import Theorems.hex_33.hex_32.Thm_Formalism_L2_Pj_I2FramePointLemmas_log_bound
import Theorems.hex_dc.hex_e7.Thm_Formalism_L2_Pj_I2FramePointLemmas_one_le_n_of_DF
import Theorems.hex_aa.hex_e7.Thm_Formalism_L2_Pj_I2FramePointLemmas_polyDeriv_rename
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_10.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_I2_I_holds
import Theorems.hex_3a.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_I2_N_holds
import Theorems.hex_56.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_I2_TorusAtDataPf_torusAtIs_holds
import Theorems.hex_0a.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_I2_TorusAtPf_torusAtLa1_holds
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_25.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_I2_soPsi_apply
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.soPsi_apply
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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
  ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections
variable {D : D7} (T : Top D) (j : ℕ)
namespace Formalism.L2.Pj
theorem _root_.solution (hL : LawsP T) (hj : InR D j) (nab : NabV (T.Q.Xo j) T.Q.c)
    (hnab : ∃ _ : StarRing (𝓞 D.host.E), IsNab (T.Q.Xo j) T.Q.c nab)
    (w : WeightFamilies.Wt D j) (P₁ : MvPolynomial (LtN (T.Q.Dw j) w.n) T.Q.c.F) (hP : P₁ ∈ harmA T.Q.c (wtA w) w.n)
    (hP₁ : IsBlockProd P₁)
    (xR : ℝ) {N : ℕ} (wR : Fin (N + 1) → Rul (T.Q.Xo j) T.Q.c) (uL : WtR D.host.E) (th tableLineDegreeFive DF cc : ℝ)
    (hw : ∀ i, wR i ∈ cusp (T.Q.Xo j) T.Q.c (T.U j) uL.1 uL.2)
    (hTV : ThetaValCSt) (hGC : GenContain T j nab xR wR uL P₁) (hFT : FrameTie T j xR wR uL th P₁)
    (hRP : RunPar T j th tableLineDegreeFive DF cc P₁) :
    I2AtFramePoints (T.U j) xR wR uL th tableLineDegreeFive DF cc := by
  classical
  intro σ hσ k x hx
  obtain ⟨x', hu, hrec, hphi, W, Wu, A, L, hpin, hl2, ρ, hρ, nb, bs, hdisj, hren, hdeg, K, hK⟩ :=
    hFT hP₁ hw σ hσ k x hx
  obtain ⟨hDF, hRP'⟩ := hRP
  obtain ⟨P, hq, hth, hP14, PP, hPP, hcc⟩ := hRP' σ hσ k x' A nb bs hdisj hdeg
  have hM0 : 0 < T.Q.l.M := by
    rcases Nat.eq_zero_or_pos T.Q.l.M with h | h
    · have := P.hq
      rw [hq, h] at this
      simp at this
    · exact h
  have hMpos : (0 : ℝ) < T.Q.l.M := by exact_mod_cast hM0
  have hπ : ReciprocityTheory.ChartRestriction.G.I2.IsPi A.T P.q ((T.Q.l.M : ℂ) • LinearMap.id) := by
    rw [hq]; exact I2FramePointLemmas.isPi_nat A.T T.Q.l.M
  have hK' : ReciprocityTheory.ChartRestriction.G.I2.IsReps A.T P.q w.n ((T.Q.l.M : ℂ) • LinearMap.id) K := by
    rw [hq]; exact hK
  have hI := ReciprocityTheory.ChartRestriction.G.I2.I_holds D.host.E A.T w.n nb bs hdisj P _ hπ A.s A.s_mem A.s_ne K hK'
  rw [hl2, one_pow, mul_one, hq] at hI
  have hNs := (ReciprocityTheory.ChartRestriction.G.I2.N_holds D.host.E A.T (T.Q.l.M ^ 2) w.n ((T.Q.l.M : ℂ) • LinearMap.id)
    (hq ▸ P.hq) (I2FramePointLemmas.isPi_nat A.T T.Q.l.M) A.s A.s_mem A.s_ne K hK).1
  obtain ⟨jb, hinj, hb⟩ := hGC σ hσ k x' W Wu A L K hK hpin
  have hLinj : Function.Injective L := by
    intro z z' hzz
    by_contra hne
    have hd : star (z - z') ≠ 0 := star_ne_zero.2 (sub_ne_zero.2 hne)
    have hpos := Wu.pos _ hd
    have h0 := hpin.2.1 (z - z') (z - z')
    rw [map_sub, hzz, sub_self] at h0
    have h00 : ReciprocityTheory.ChartRestriction.G.I2.Hf (0 : ReciprocityTheory.ChartRestriction.G.I2.Vsp A.T.dim) 0 = 0 := by
      simp [ReciprocityTheory.ChartRestriction.G.I2.Hf]
    rw [h00] at h0
    have h0' : hermForm Wu.Hm (star (z - z')) (star (z - z')) = 0 := star_eq_zero.1 h0.symm
    rw [h0'] at hpos
    simp at hpos
  have hρi : Function.Injective ρ := by
    intro y y' hy
    have h' : L (Pi.single (W.e.symm y) 1) = L (Pi.single (W.e.symm y') 1) := by rw [hρ, hρ, hy]
    have h'' := hLinj h'
    by_contra hne
    have hne' : W.e.symm y ≠ W.e.symm y' := fun h => hne (W.e.symm.injective h)
    have := congrFun h'' (W.e.symm y)
    simp [hne'] at this
  have hρ'i : Function.Injective (fun l : LtN (T.Q.Dw j) w.n =>
      ((l.2.2, ρ ⟨l.1, l.2.1⟩) : ReciprocityTheory.ChartRestriction.G.I2.Letter w.n A.T.dim)) := by
    rintro ⟨τ, i, b⟩ ⟨τ', i', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hb, hr⟩ := h
    have := hρi hr
    simp only [Sigma.mk.inj_iff] at this
    obtain ⟨rfl, hi⟩ := this
    obtain rfl := eq_of_heq hi
    subst hb
    rfl
  have hdir : (fun l : LtN (T.Q.Dw j) w.n => Pi.single l.2.2 (L (Pi.single (W.e.symm ⟨l.1, l.2.1⟩) 1))) =
      ReciprocityTheory.ChartRestriction.G.I2.dir ∘ (fun l : LtN (T.Q.Dw j) w.n =>
        ((l.2.2, ρ ⟨l.1, l.2.1⟩) : ReciprocityTheory.ChartRestriction.G.I2.Letter w.n A.T.dim)) := by
    funext l
    simp only [Function.comp_apply, ReciprocityTheory.ChartRestriction.G.I2.dir, hρ]
  have hpt : ∀ b ∈ K, ‖ReciprocityTheory.ChartRestriction.G.I2.polyDeriv (ReciprocityTheory.ChartRestriction.G.I2.P1 bs) ReciprocityTheory.ChartRestriction.G.I2.dir
      (A.T.U (T.Q.l.M ^ 2) b (ReciprocityTheory.ChartRestriction.G.I2.s0 A.T ((T.Q.l.M : ℂ) • LinearMap.id) A.s)) 0‖ ≤
      (T.Q.l.M : ℝ) ^ P₁.totalDegree * recNrm (T.U j σ) xR uL.1 uL.2 (wR (jb b)) k x'.1 := by
    intro b hbK
    obtain ⟨xd, x2, f, hf, hx2a, hx2b, hbeq, hle⟩ := hb b hbK
    have hv := hTV D T hL j hj nab hnab w xd P₁ hP f hf σ hσ k x' hu W Wu A L hpin x2 hx2a hx2b
    have hdiff : Differentiable ℂ (A.T.U (T.Q.l.M ^ 2) b
        (ReciprocityTheory.ChartRestriction.G.I2.s0 A.T ((T.Q.l.M : ℂ) • LinearMap.id) A.s)) := (hNs b hbK).1
    rw [← hbeq, hdir, ← I2FramePointLemmas.polyDeriv_rename (I2FramePointLemmas.contDiffAt_of_diff hdiff 0) _ hρ'i, hren] at hv
    have hn : ‖toC (evR (T.Q.Xo j) T.Q.c f ((T.U j σ).un k x'))‖ = ((T.Q.l.M : ℝ)⁻¹) ^ P₁.totalDegree *
        ‖ReciprocityTheory.ChartRestriction.G.I2.polyDeriv (ReciprocityTheory.ChartRestriction.G.I2.P1 bs) ReciprocityTheory.ChartRestriction.G.I2.dir
          (A.T.U (T.Q.l.M ^ 2) b (ReciprocityTheory.ChartRestriction.G.I2.s0 A.T ((T.Q.l.M : ℂ) • LinearMap.id) A.s)) 0‖ := by
      rw [hv, norm_mul, norm_pow, norm_inv, Complex.norm_natCast, norm_star]
    rw [hn] at hle
    calc _ = (T.Q.l.M : ℝ) ^ P₁.totalDegree * (((T.Q.l.M : ℝ)⁻¹) ^ P₁.totalDegree *
          ‖ReciprocityTheory.ChartRestriction.G.I2.polyDeriv (ReciprocityTheory.ChartRestriction.G.I2.P1 bs) ReciprocityTheory.ChartRestriction.G.I2.dir
            (A.T.U (T.Q.l.M ^ 2) b (ReciprocityTheory.ChartRestriction.G.I2.s0 A.T ((T.Q.l.M : ℂ) • LinearMap.id) A.s)) 0‖) := by
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hMpos.ne', one_pow, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
  have hsum : ∑ b ∈ K, ‖ReciprocityTheory.ChartRestriction.G.I2.polyDeriv (ReciprocityTheory.ChartRestriction.G.I2.P1 bs) ReciprocityTheory.ChartRestriction.G.I2.dir
      (A.T.U (T.Q.l.M ^ 2) b (ReciprocityTheory.ChartRestriction.G.I2.s0 A.T ((T.Q.l.M : ℂ) • LinearMap.id) A.s)) 0‖ ^ 2 ≤
      (T.Q.l.M : ℝ) ^ (2 * P₁.totalDegree) * ∑ i, recNrm (T.U j σ) xR uL.1 uL.2 (wR i) k x'.1 ^ 2 := by
    calc _ ≤ ∑ b ∈ K, ((T.Q.l.M : ℝ) ^ P₁.totalDegree *
          recNrm (T.U j σ) xR uL.1 uL.2 (wR (jb b)) k x'.1) ^ 2 :=
          Finset.sum_le_sum fun b hb => pow_le_pow_left₀ (norm_nonneg _) (hpt b hb) 2
      _ = (T.Q.l.M : ℝ) ^ (2 * P₁.totalDegree) *
          ∑ b ∈ K, recNrm (T.U j σ) xR uL.1 uL.2 (wR (jb b)) k x'.1 ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Finset.sum_image (f := fun i => recNrm (T.U j σ) xR uL.1 uL.2 (wR i) k x'.1 ^ 2)
            (fun a ha b hb h => hinj ha hb h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hS := hI.trans hsum
  have hJpos := I2FramePointLemmas.jbound_pos A.T P w.n
  have hn1 : 1 ≤ w.n := I2FramePointLemmas.one_le_n_of_DF bs P.hDF
  have hdgR : ((ReciprocityTheory.ChartRestriction.G.I2.DF bs : ℕ) : ℝ) = DF := by rw [hdeg]; exact hDF
  have hlog := I2FramePointLemmas.log_bound A.T P w.n hn1 T.Q.l.M hq tableLineDegreeFive cc PP hP14 hPP (by rw [hdgR]; exact hcc)
  have hph : ReciprocityTheory.ChartRestriction.G.I2.phiFD ((T.U j σ).X k) th x = P.ph := by
    rw [← hphi, ReciprocityTheory.ChartRestriction.G.I2.Par.ph, hth]
    exact ((ReciprocityTheory.ChartRestriction.G.I2.TorusAtPf.torusAtLa1_holds _ _ _ x'.1 x'.2 A.T
      (ReciprocityTheory.ChartRestriction.G.I2.TorusAtDataPf.torusAtIs_holds _ _ _ _ A)).2 th).symm
  rw [hph]
  simp only [← hrec]
  set S := ∑ i, recNrm (T.U j σ) xR uL.1 uL.2 (wR i) k x'.1 ^ 2 with hSdef
  have hMp : (0 : ℝ) < (T.Q.l.M : ℝ) ^ (2 * P₁.totalDegree) := pow_pos hMpos _
  have hS0 : 0 < S := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hMp.le (not_lt.1 h)
    linarith
  rw [Real.log_sqrt hS0.le]
  have hlJ : Real.log (P.Jbound w.n) ≤ ((2 * P₁.totalDegree : ℕ) : ℝ) * Real.log T.Q.l.M + Real.log S := by
    have := Real.log_le_log hJpos hS
    rwa [Real.log_mul hMp.ne' hS0.ne', Real.log_pow] at this
  push_cast at hlJ
  rw [hDF] at hlJ
  rw [hdgR] at hlog
  linarith
end Formalism.L2.Pj
