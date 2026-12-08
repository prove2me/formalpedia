-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.srcHalf1_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T01:57:18.658335+00:00
-- url     : https://prove2.me/submissions/ea630d89-246e-431e-9857-e1951848f56a

import Definitions.hex_5d.hex_19.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Beyond44OfRestRawTail
import Definitions.hex_d0.hex_b9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_TestFlat
import Definitions.hex_ad.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SegFormZeroRight
import Definitions.hex_e7.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PairedLiftAtOfIdentity
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_27.hex_f3.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_isGLW_one
import Theorems.hex_82.hex_71.Thm_Formalism_MainNotions_ColumnSystems_Pf_ord_all
import Theorems.hex_67.hex_02.Thm_Formalism_MainNotions_ColumnSystems_Pf_scale_one_mem
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_92.hex_f5.Thm_Formalism_MainNotions_G_dvrOfStd_sq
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc H : ℝ} (hCm : 13 ≤ Cm) (hCt : 30 ≤ Ct)
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 H X)
    (h44 : CoarseMultiplicityAtIdentity C0 CYb Cde Ck CD Cb CE1 CE2 Cc) (hM : MonoAt) (hP : PlaneAt) (hI : SymIntAt C0 CE1 CE2) :
    SrcHalfAt1 C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc := by
  intro X _ _ W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ jO w hS hH hc hc1 φ hφ h Θ hΘ e he hsrc hgE β hβ s hs
  letI : Algebra (WF X.p X.n') O := algOfIdent jO φ
  have hD1 : D1num X := ⟨hS.1.prime, hS.1.five_le, hS.1.two_le, hS.1.even⟩
  have St := hstd X hD1 hH hc
  have hw0 : w ≠ 0 := hS.2.1.ne_zero
  haveI : IsFractionRing O Kf := hS.1.frac_O

  have hmar : 13 * X.k * X.N1 * X.Q * (X.c : ℝ) + 12 * (X.c : ℝ) ≤ X.m0 Cm := by
    have hk : 0 ≤ X.k := by unfold Loc.k; positivity
    have hQ : 0 ≤ X.Q := by unfold Loc.Q; positivity
    have h1 : 0 ≤ X.k * X.N1 * X.Q * (X.c : ℝ) := by positivity
    unfold Loc.m0 m0G4 m1G4
    nlinarith
  have hs' : ∀ j, s j ∈ (blockData X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j)
      (13 * X.k * X.N1 * X.Q * (X.c : ℝ) + 12 * (X.c : ℝ)) (β j)).SSZ O (r := X.m) := fun j =>
    hM O X.p X.m _ _ _ (β j) _ _ hmar (hs j)
  have h44' := h44 X O (dvrOfStd hS) (dvrOfStd_sq hS) hD1 hH hc (12 * (X.c : ℝ)) (Or.inr rfl) β hβ s hs'
  have hg : IsGLW (1 : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n')) := TF.isGLW_one _
  generalize hg1 : (1 : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n')) = g at hgE h44' hg ⊢
  obtain ⟨F, hFP, hA, hcong, hg'⟩ := h44'
  let F' : ↥((Pol (KK O) (ι := X.TT × Bool) (X.m + 1) (hhDegs X.TT X.aT X.bT)).restrictScalars O) := ⟨F, hFP⟩
  refine ⟨F', ?_, hcong⟩
  obtain ⟨h1, h2, h3⟩ := hΘ
  set o := ∑ j, blockOrd X.p (X.seg C0 CE1 CE2 j) (β j) with ho
  have hot : o ≤ ⌊X.t0 C0 Ct⌋₊ := Nat.le_floor (ord_all St hCt β hβ)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  ·
    have hAo : InA (O := O) (((w ^ o : O) • F' : ↥((Pol (KK O) (ι := X.TT × Bool) (X.m + 1)
        (hhDegs X.TT X.aT X.bT)).restrictScalars O)) : MvPolynomial ((X.TT × Bool) × Fin (X.m + 1)) (KK O)) := by
      have : (((w ^ o : O) • F' : ↥((Pol (KK O) (ι := X.TT × Bool) (X.m + 1)
          (hhDegs X.TT X.aT X.bT)).restrictScalars O)) : MvPolynomial ((X.TT × Bool) × Fin (X.m + 1)) (KK O)) =
          C (algebraMap O (KK O) ((dvrOfStd hS).w ^ o)) * F := by
        rw [Submodule.coe_smul, Algebra.smul_def, MvPolynomial.algebraMap_apply]
        rfl
      rw [this]; exact hA
    have hmem := (h1 _).1 hAo
    rw [map_smul] at hmem
    rw [hsrc]
    have hne : algebraMap O Kf w ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O Kf)).2 hw0
    have key : ∀ v : ↥(VHH (m := X.m) Kf X.TT X.aT X.bT),
        (algebraMap O Kf w ^ (-(⌊X.t0 C0 Ct⌋₊ : ℤ))) • ((w ^ ⌊X.t0 C0 Ct⌋₊ : O) • v) = v := by
      intro v
      rw [← algebraMap_smul Kf (w ^ ⌊X.t0 C0 Ct⌋₊) v, smul_smul, map_pow, zpow_neg, zpow_natCast,
        inv_mul_cancel₀ (pow_ne_zero _ hne), one_smul]
    refine ⟨(w ^ (⌊X.t0 C0 Ct⌋₊ - o)) • ((w ^ o) • Θ F'), ?_, ?_⟩
    · exact Submodule.smul_mem _ _ hmem
    · show (algebraMap O Kf w ^ (-(⌊X.t0 C0 Ct⌋₊ : ℤ))) • ((w ^ (⌊X.t0 C0 Ct⌋₊ - o)) • ((w ^ o) • Θ F')) = Θ F'
      rw [smul_smul, ← pow_add, Nat.sub_add_cancel hot]
      exact key _
  ·
    have hint : InWjRg X.p X.n' O w 1 (hhLetters X.TT) g F 0 := by
      intro mm
      obtain ⟨a, ha⟩ := hI X O _ β s hs' mm
      obtain ⟨b, hb⟩ := hcong mm
      refine ⟨a + w ^ X.c * b, ?_⟩
      have e1 := congrArg (fun P => P) (sub_add_cancel (liftSubst X.p X.n' O w 1 (hhLetters X.TT) g F)
        (symFam (KK O) X.p C0 CE1 CE2 X β s))
      rw [pow_zero, one_mul, map_add, ← ha]
      have : (dvrOfStd hS).w = w := rfl
      rw [this] at hb
      rw [← hb, ← MvPolynomial.coeff_add, add_sub_cancel]
    have := (h2 g hg e hgE F' 0).1 hint
    have h0 : (algebraMap O Kf w ^ ((0 : ℕ) : ℤ)) = 1 := by simp
    rw [h0] at this
    exact scale_one_mem this
  ·
    refine (Submodule.mem_iInf _).2 fun e' => (Submodule.mem_iInf _).2 fun hh => ?_
    obtain ⟨he', hsrc', hne⟩ := hh
    obtain ⟨g', hg'1, hg'E⟩ := h3 e' he' (hsrc'.trans hsrc)
    have hpl : ratPlane X.p X.n' 1 g' ≠ ratPlane X.p X.n' 1 g := fun heq =>
      hne (hP X.p X.n' W Qq X.m φ h g g' e e' hS.1.frac_alt hg hg'1 hgE hg'E heq)
    have := hg' g' hg'1 hpl
    exact (h2 g' hg'1 e' hg'E F' X.c).1 this
end Formalism.MainNotions.ColumnSystems.Pf
