-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.stmtFTa_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:48:20.686176+00:00
-- url     : https://prove2.me/submissions/354936b4-8f8a-44df-94fd-4bbcd8d23ccd

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_7a.hex_a7.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_eps_pos
import Theorems.hex_3f.hex_54.Thm_Formalism_MainNotions_G_TopChoiceBounds_const_le_rpow_eventually
import Theorems.hex_05.hex_bb.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_a
import Theorems.hex_d6.hex_52.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_cand
import Theorems.hex_7a.hex_3b.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_O_of
import Theorems.hex_ff.hex_c5.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_NB
import Theorems.hex_86.hex_18.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_H_ev
import Theorems.hex_94.hex_ae.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_Ta_at
import Theorems.hex_73.hex_51.Thm_P2M_Formalism_MainNotions_G_TopChoiceBounds_bt_X_S_d53e4e3eee03
import Theorems.hex_f7.hex_67.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_bo
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : CornerGLContinuity.FamilyWeightSum Fm := by
  rintro hM ⟨C, xT, hT⟩
  have he := family_eps_pos Fm
  obtain ⟨Ce, xH, hH⟩ := bt_H_ev Fm
  obtain ⟨xC, hxC⟩ := Filter.eventually_atTop.1
    ((const_le_rpow_eventually (max C 0) (eps / 2) (by positivity)).and (Filter.eventually_gt_atTop Fm.x1))
  refine ⟨4 * (2 * max C 0 + 1), max (max xT xH) xC, fun x => 8 * x ^ (-(eps / 2)), ?_, fun x hx i => ?_⟩
  · have := (tendsto_rpow_neg_atTop (y := eps / 2) (by positivity)).const_mul 8
    simpa using this
  have hxT : xT ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxH : xH ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  obtain ⟨hCy, hx1⟩ := hxC x (le_trans (le_max_right _ _) hx)
  have H := hH x hxH i
  have hX := Fm.L_x x i hx1
  have hE := Fm.L_eps x i
  have hx0 : 0 < x := lt_trans (lt_trans one_pos Fm.one_lt_family_threshold) hx1
  have ha1 := bt_a (Fm.L x i).sc

  have hT' : CornerGLContinuity.CutSizes (Fm.D x i) (Fm.L x i) (Fm.Gx x i) Fm.GK (max C 0) := by
    intro p hpX
    obtain ⟨h1, h2⟩ := hT x hxT i p hpX
    have hle : C ≤ max C 0 := le_max_left _ _
    refine ⟨fun t0 ht0 => ?_, fun hne => ?_⟩
    · obtain ⟨a1, a2⟩ := h1 t0 ht0
      have hz : 0 ≤ ((Nv (Fm.Gx x i) p t0 : ℝ)) * (Fm.L x i).sc.a / (p : ℝ) := by
        have : 0 < (Fm.L x i).sc.a := lt_trans one_pos ha1
        positivity
      have := mul_le_mul_of_nonneg_right hle hz
      have e : ∀ c : ℝ, c * (Nv (Fm.Gx x i) p t0 : ℝ) * (Fm.L x i).sc.a / (p : ℝ) =
          c * ((Nv (Fm.Gx x i) p t0 : ℝ) * (Fm.L x i).sc.a / (p : ℝ)) := fun c => by ring
      rw [e] at a1 a2 ⊢
      exact ⟨le_trans a1 this, le_trans a2 this⟩
    · obtain ⟨hp, _, _, _, _⟩ := bt_cand (Fm.Gx x i) Fm.GK _ _ p hne
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have hz : 0 ≤ ((Fm.D x i).R.f : ℝ) * ((Fm.D x i).R.k : ℝ) ^ 2 * Real.logb p (Fm.L x i).sc.a :=
        mul_nonneg (by positivity) (Real.logb_nonneg hp1 ha1.le)
      have := mul_le_mul_of_nonneg_right hle hz
      have h3 := h2 hne
      linarith only [this, h3]
  have hNB : ∀ p t0, t0 ∈ VV (Fm.Gx x i) Fm.GK (aL (Fm.L x i)) (bL (Fm.L x i)) p →
      1 ≤ (Nv (Fm.Gx x i) p t0 : ℝ) * ((Fm.L x i).sc.a / p) := by
    intro p t0 ht0
    obtain ⟨_, hpX, _, _, _⟩ := bt_cand (Fm.Gx x i) Fm.GK _ _ p (Finset.ne_empty_of_mem ht0)
    exact bt_NB _ _ H.forty_le_bound p t0 (bt_O_of _ _ Ce _ H p hpX t0 ht0).1
  have hmain := bt_Ta_at (Fm.Gx x i) Fm.GK (max C 0) (le_max_right _ _) (hM x i)
    (fun w => (Fm.fills x hx1 i w).2.2.2.2.1) hT' hNB
  unfold CornerGLContinuity.WeightSumBound at hmain ⊢
  refine le_trans hmain (add_le_add le_rfl ?_)
  beta_reduce

  have hb : (Fm.L x i).sc.b ^ (8 * x ^ (-(eps / 2))) = Real.exp ((Fm.L x i).sc.x ^ ((Fm.L x i).sc.eps / 2)) ^ 8 := by
    unfold Scale.b Scale.L
    rw [hX, hE, ← Real.exp_mul, ← Real.exp_nat_mul]
    congr 1
    have : x ^ eps = x ^ (eps / 2) * x ^ (eps / 2) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    rw [this, Real.rpow_neg hx0.le]
    have hne : x ^ (eps / 2) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    field_simp
    push_cast
    ring
  rw [hb]
  have hX1 : (1 : ℝ) ≤ (Fm.L x i).sc.X' := by
    unfold Scale.X'
    exact Real.one_le_exp (Real.rpow_nonneg (lt_trans one_pos (Fm.L x i).sc.one_lt_alt).le _)
  refine bt_bo H.forty_le_bound (le_max_right _ _) ?_ (n := ((Fm.D x i).R.n : ℝ)) ?_ (Nat.cast_nonneg _) H.n (Nat.cast_nonneg _) H.k
    (Real.log_nonneg ha1.le) H.la hX1 (bt_X'S _) (Nat.cast_nonneg _) (Nat.ceil_lt_add_one (by linarith only [hX1])).le
  · rw [hX, hE]
    linarith only [hCy, Real.add_one_le_exp (x ^ (eps / 2))]
  · unfold Ranks.f
    push_cast
    ring
end Formalism.MainNotions.G.TopChoiceBounds
