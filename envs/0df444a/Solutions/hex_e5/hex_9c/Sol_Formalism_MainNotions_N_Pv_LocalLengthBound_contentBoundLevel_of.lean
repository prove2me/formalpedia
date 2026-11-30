-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.contentBoundLevel_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:40:47.05483+00:00
-- url     : https://prove2.me/submissions/7e3c602d-4729-4e29-b90c-8c196d2bf6ff

import Definitions.hex_30.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LengthBoundOfHypotheses
import Definitions.hex_c7.hex_8c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SemisimpleLetterIffForallMem
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_4b.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSeriesDeltaZero
import Theorems.hex_eb.hex_35.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_pullJ_Q
import Theorems.hex_7f.hex_cf.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_trunc_DL
import Theorems.hex_1b.hex_d6.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_smulSeries_delta_zero
import Theorems.hex_cd.hex_4f.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_lowerBound_delta_zero
import Theorems.hex_13.hex_3d.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_LB_of_mul
import Theorems.hex_ea.hex_b7.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_pullJ_LB
import Theorems.hex_75.hex_58.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_map_pullJ
import Theorems.hex_e0.hex_64.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_vals_of_div
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ca.hex_d3.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Q_eq_q
import Theorems.hex_ef.hex_0e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_add
import Theorems.hex_51.hex_a5.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_mono
import Theorems.hex_41.hex_54.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_smulS
import Theorems.hex_5e.hex_e1.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_sub
import Theorems.hex_06.hex_d2.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_X_pow
import Theorems.hex_dc.hex_dc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_mul
import Theorems.hex_0f.hex_d2.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_sub
import Theorems.hex_31.hex_ff.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_mem_Nl
import Theorems.hex_22.hex_eb.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_osmul_comm
import Theorems.hex_6b.hex_80.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qp_eq_unit
import Theorems.hex_e9.hex_30.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_eta_lt
import Theorems.hex_af.hex_aa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_le
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_9f.hex_e0.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_parity_succ
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b2.hex_e6.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_map_smulA
import Theorems.hex_d1.hex_03.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_map_smulO
import Theorems.hex_96.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_p_ne_zero
import Theorems.hex_ae.hex_d9.Thm_Formalism_MainNotions_UnusedSlot80_LevR_filLev_zero
import Theorems.hex_64.hex_a1.Thm_Formalism_MainNotions_UnusedSlot80_SatW_smul_cancel
import Theorems.hex_91.hex_62.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_uniformizer_mem_delta_invariants
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_eb.hex_d8.Thm_Formalism_MainNotions_WachCoordinates_Br_Q_eq_q
import Theorems.hex_a9.hex_ed.Thm_Formalism_MainNotions_WachCoordinates_Br_map_smulA
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_f9.hex_35.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_jumpsLet__aba9bb0b6626
import Theorems.hex_bb.hex_3c.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_jumpsLet__c81dfb4865c4
import Theorems.hex_26.hex_fc.Thm_P2M_Formalism_MainNotions_UnusedSlot35_DssRec____unit_023a25bd79e1
import Theorems.hex_75.hex_1f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW__D_smulA__1cb2a29d54bc
import Theorems.hex_be.hex_bb.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_finrank_one_of_bij__a57de72e7ded
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [NeZero n] (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hLev : Formalism.MainNotions.WachCoordinates.LevelMapHodgeFiltration W)
    (hφN : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ (c : ZMod n) (ζ : LL), IsPrimitiveRoot ζ PD.p →
      ∀ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T) (j : ℤ), j < k →
        W.levN T c ζ ⟨_, hk⟩ j = 0)
    (hT2 : Formalism.MainNotions.CrystallineLiftingInputs.TTool2 W) (hTH : Formalism.MainNotions.CrystallineLiftingInputs.THor W) (hG : Formalism.MainNotions.RamifiedCoefficientChains.S9.LemmaGs W)
    (hE : Formalism.MainNotions.RamifiedCoefficientChains.DcrisExactStrict PD LL) (hC : Formalism.MainNotions.RamifiedCoefficientChains.CrysSubQuot PD LL)
    (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL) : ContentBoundLevel W := by
  intro d T₁ T₂ F b S η m hset c hc
  have hset' := hset
  obtain ⟨hCA, hl, hn, ⟨hDom, hDVR, hFrac⟩, -, hSur, -, -, -, -⟩ := hset'
  haveI := hDom
  haveI := hDVR
  haveI := hFrac
  have hCA' := hCA
  obtain ⟨hbij, hs, hp2⟩ := hCA
  have hK1 : Module.finrank K₀ K = 1 := Formalism.MainNotions.UnusedSlot80.SatW.finrank_one_of_bij' hbij
  obtain ⟨-, -, h9₁⟩ := h9 T₁ hSur.1 hs hp2
  obtain ⟨hR, hmod₁⟩ := h9₁ hK1
  obtain ⟨-, -, h9₂⟩ := h9 T₂ hSur.2.1 hs hp2
  obtain ⟨-, hmod₂⟩ := h9₂ hK1
  have hT₁ := hSur.1
  have hT₂ := hSur.2.1
  have h5₁ := h5 T₁ (boxM d b S η) (boxH d b S η) hT₁ (rk_jumpsLet₁ W hset)
  have h5₂ := h5 T₂ (boxM d b S η) (boxH d b S η) hT₂ (rk_jumpsLet₂ W hE hC hQ hset)
  have hcD : (c.val + d) % 2 = 0 := (Finset.mem_filter.1 hc).2
  have hc1 : ((c - 1).val + d) % 2 = 1 := by
    have := Formalism.MainNotions.RamifiedCoefficientChains.S9.parity_succ hn d (c - 1)
    rw [sub_add_cancel] at this
    omega
  have hMc : boxM d b S η c = b c + S := if_pos hcD
  have hM₁ : ∀ z ∈ W.Nl T₁ (c - 1), W.Q ^ (b c + S) • W.φD T₁ z ∈ W.N T₁ := by
    rw [← hMc]; exact h5₁.1 c
  have hM₂ : ∀ z ∈ W.Nl T₂ (c - 1), W.Q ^ (b c + S) • W.φD T₂ z ∈ W.N T₂ := by
    rw [← hMc]; exact h5₂.1 c
  have hπU := Formalism.MainNotions.UnusedSlot35.DssRec.π₀_unit W h9 hCA' T₁ hT₁
  obtain ⟨U, hU⟩ := qp_eq_unit W hs hR
  have hp : (PD.p : LL) ≠ 0 := Formalism.MainNotions.UnusedSlot80.ArcF.p_ne_zero W

  obtain ⟨E, hE', hGx⟩ := hG d T₁ T₂ F b S η m hset (c - 1) hc1
  have e12 : c - 1 - 2 = c - 1 - 1 - 1 := by ring
  rw [e12] at hGx
  set gG : ℤ := ⌈(E : ℝ) + Formalism.MainNotions.CrystallineLiftingInputs.sig2 PD.p (Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S + η) +
    ((b (c - 1 - 1) + S : ℕ) : ℝ) - (b (c - 1) : ℝ)⌉ with hgG
  set σ₁ : ℕ := ⌈(((1 : ℕ) : ℝ) + ((b c + S : ℕ) : ℝ)) / ((PD.p : ℝ) - 1) + 1⌉₊ with hσ₁
  have hTC : Formalism.MainNotions.CrystallineLiftingInputs.TCase PD.p 1 1 (b c + S) σ₁ := Or.inl ⟨rfl, le_rfl, rfl⟩
  obtain ⟨hTT, hnat⟩ := hT2 hCA' hl 1 1 (b c + S) σ₁ hTC
  refine ⟨(σ₁ : ℤ) + gG, ?_, fun ell hellD hellC => ?_⟩
  · have hl1 : (0 : ℝ) < (PD.p : ℝ) - 1 := by
      have : (11 : ℝ) ≤ PD.p := by exact_mod_cast hl
      linarith
    have h1 := Nat.ceil_lt_add_one (a := (((1 : ℕ) : ℝ) + ((b c + S : ℕ) : ℝ)) / ((PD.p : ℝ) - 1) + 1)
      (by positivity)
    have h2 := Int.ceil_lt_add_one ((E : ℝ) + Formalism.MainNotions.CrystallineLiftingInputs.sig2 PD.p (Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S + η) +
      ((b (c - 1 - 1) + S : ℕ) : ℝ) - (b (c - 1) : ℝ))
    have hEle : (E : ℝ) ≤ Formalism.MainNotions.RamifiedCoefficientChains.S9.EG PD.p (Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S) η S := by
      refine hE'.trans ?_
      rw [Formalism.MainNotions.RamifiedCoefficientChains.S9.EG]
      have : 3 * Formalism.MainNotions.RamifiedCoefficientChains.aR PD.p (Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S + η) ≤
          3 * (Formalism.MainNotions.RamifiedCoefficientChains.S9.aN PD.p (Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S + η) : ℝ) := by
        have := Nat.le_ceil (Formalism.MainNotions.RamifiedCoefficientChains.aR PD.p (Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S + η))
        unfold Formalism.MainNotions.RamifiedCoefficientChains.S9.aN; linarith
      have := div_le_div_of_nonneg_right
        (a := 3 * Formalism.MainNotions.RamifiedCoefficientChains.aR PD.p (Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S + η) + S + 2 * η)
        (b := 3 * (Formalism.MainNotions.RamifiedCoefficientChains.S9.aN PD.p (Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S + η) : ℝ) + S + 2 * η)
        (by linarith) hl1.le
      linarith
    have hs2 : Formalism.MainNotions.CrystallineLiftingInputs.sig2 PD.p (Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S + η) =
        Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig₂ PD.p (Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S + η) := by
      simp only [Formalism.MainNotions.CrystallineLiftingInputs.sig2, Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig₂]
    rw [hσ₁, hgG]
    push_cast at h1 h2 ⊢
    rw [hs2] at h2
    have hnum : (1 + ((b c : ℝ) + (S : ℝ))) / ((PD.p : ℝ) - 1) =
        ((b c : ℝ) + (S : ℝ) + 1) / ((PD.p : ℝ) - 1) := by ring
    rw [hs2] at ⊢
    linarith [hnum]
  · obtain ⟨n₁, hn₁N, hFN, hn₁D, hcmp⟩ := hGx ell hellD hellC
    set Bn : ℕ := b c + S with hBn
    have hn₁Δ : n₁ ∈ W.NΔ T₁ := ⟨hn₁N, hn₁D.2⟩
    obtain ⟨x', hx'Δ, hx'e⟩ := hmod₁.2 n₁ hn₁Δ
    have hn₁I : Formalism.MainNotions.CrystallineLiftingInputs.InI W T₁ (c - 1) n₁ :=
      ⟨hn₁D, ⟨0, 0, by simpa using hn₁N⟩, ⟨x', hx'Δ.1, hx'Δ.2, by rw [pow_one]; exact hx'e⟩⟩
    obtain ⟨z₁, hz₁⟩ := (hTT T₁ hT₁ (c - 1)).1 n₁ hn₁I
    obtain ⟨hz₁P, p₁, hp₁, hγz⟩ := (hTT T₁ hT₁ (c - 1)).2.1 n₁ z₁ hn₁I hz₁
    have hQz : W.Q ^ Bn • z₁ ∈ W.N T₁ := by
      have e : z₁ = (z₁ - ((PD.p : ℕ) : O) ^ σ₁ • ((W.φD T₁) ^ 1) n₁) +
          ((PD.p : ℕ) : O) ^ σ₁ • ((W.φD T₁) ^ 1) n₁ := by abel
      rw [e, smul_add, osmul_comm W T₁]
      refine (W.N T₁).add_mem (pullJ_Q W T₁ hM₁ hz₁P) ?_
      rw [← algebraMap_smul (LetA O n), pow_one]
      exact (W.N T₁).smul_mem _ (hM₁ n₁ (mem_Nl W T₁ hn₁N hn₁D.1))
    have hUQ : ∀ (T : LocLat G Qp LL O) (x : W.DD T), W.Q ^ Bn • x ∈ W.N T →
        Formalism.MainNotions.LiftingTheory.qp W ^ Bn • x ∈ W.N T := fun T x hx => by
      rw [hU, mul_pow, mul_smul]; exact (W.N T).smul_mem _ hx
    have hz₁D := trunc_DL W T₁ hz₁ hn₁D
    have hy'N : Formalism.MainNotions.LiftingTheory.qp W ^ Bn • p₁ ∈ W.N T₁ := hUQ T₁ _ (pullJ_Q W T₁ hM₁ hp₁)
    have hy'eq : W.π₀ • (Formalism.MainNotions.LiftingTheory.qp W ^ Bn • p₁) = W.γ T₁ z₁ - z₁ := by
      rw [hγz, Formalism.MainNotions.CrystallineLiftingInputs.fMX, pow_one, mul_smul]
    have hz₁I : Formalism.MainNotions.CrystallineLiftingInputs.InI W T₁ c z₁ := by
      refine ⟨hz₁D, ⟨1, Bn, ?_⟩, ⟨Formalism.MainNotions.LiftingTheory.qp W ^ Bn • p₁, hy'N, fun δ hδ => ?_, ?_⟩⟩
      · simpa [Formalism.MainNotions.LiftingTheory.pk] using hUQ T₁ z₁ hQz
      · apply Formalism.MainNotions.UnusedSlot80.SatW.smul_cancel W T₁ hπU
        calc W.π₀ • W.γD T₁ δ (Formalism.MainNotions.LiftingTheory.qp W ^ Bn • p₁)
            = W.γD T₁ δ (W.π₀ • (Formalism.MainNotions.LiftingTheory.qp W ^ Bn • p₁)) := by
              rw [Formalism.MainNotions.UnusedSlot80.SatW.γD_smulA' W T₁ δ W.π₀ (Formalism.MainNotions.LiftingTheory.qp W ^ Bn • p₁),
                Formalism.MainNotions.UnusedSlot80.UnivC.uniformizer_mem_delta_invariants W δ hδ]
          _ = W.γD T₁ δ (W.γ T₁ z₁ - z₁) := by rw [hy'eq]
          _ = W.γ T₁ z₁ - z₁ := by
              rw [map_sub]
              show W.γD T₁ δ (W.γD T₁ W.gam z₁) - W.γD T₁ δ z₁ = W.γD T₁ W.gam z₁ - z₁
              rw [← W.γD_mul, mul_comm, W.γD_mul, hz₁D.2 δ hδ]
          _ = W.π₀ • (Formalism.MainNotions.LiftingTheory.qp W ^ Bn • p₁) := hy'eq.symm
      · rw [pow_one, hy'eq]

    have hFD : Formalism.MainNotions.CrystallineLiftingInputs.DL W T₂ (c - 1) (W.map F n₁) :=
      ⟨by rw [← Formalism.MainNotions.UnusedSlot80.ArcC.map_smulA, hn₁D.1], fun δ hδ => by rw [← W.map_γ, hn₁D.2 δ hδ]⟩
    have hFI : Formalism.MainNotions.CrystallineLiftingInputs.InI W T₂ (c - 1) (W.map F n₁) := by
      refine ⟨hFD, ⟨0, 0, by simpa using hFN⟩, ⟨W.map F x', W.map_N F hT₁ hT₂ _ hx'Δ.1,
        fun δ hδ => by rw [← W.map_γ, hx'Δ.2 δ hδ], ?_⟩⟩
      rw [pow_one, ← Formalism.MainNotions.UnusedSlot80.ArcC.map_smulA, ← hx'e, map_sub]
      show W.γD T₂ W.gam (W.map F n₁) - W.map F n₁ = W.map F (W.γD T₁ W.gam n₁) - W.map F n₁
      rw [W.map_γ]
    have hFNl : W.map F n₁ ∈ W.Nl T₂ (c - 1) := mem_Nl W T₂ hFN hFD.1
    have hB : W.Q ^ Bn • W.map F z₁ ∈ W.N T₂ := by
      have hP := map_pullJ W F hT₁ hT₂ hz₁P
      rw [map_sub, Formalism.MainNotions.UnusedSlot80.ArcC.map_smulO, pow_one, W.map_φ] at hP
      have e : W.map F z₁ = (W.map F z₁ - ((PD.p : ℕ) : O) ^ σ₁ • W.φD T₂ (W.map F n₁)) +
          ((PD.p : ℕ) : O) ^ σ₁ • W.φD T₂ (W.map F n₁) := by abel
      rw [e, smul_add, osmul_comm W T₂]
      refine (W.N T₂).add_mem (pullJ_Q W T₂ hM₂ hP) ?_
      rw [← algebraMap_smul (LetA O n)]
      exact (W.N T₂).smul_mem _ (hM₂ _ hFNl)
    refine ⟨z₁, hz₁I, hB, fun ζ hζ u hu hu0 dd hddLB hdde => ?_⟩
    obtain ⟨z', hz'⟩ := (hTT T₂ hT₂ (c - 1)).1 _ hFI
    obtain ⟨hz'P, -⟩ := (hTT T₂ hT₂ (c - 1)).2.1 _ z' hFI hz'
    obtain ⟨p', hp', hnatE⟩ := hnat T₁ T₂ F hT₁ hT₂ (c - 1) n₁ z₁ z' hn₁I hz₁ hz'
    have hQz' : W.Q ^ Bn • z' ∈ W.N T₂ := by
      have e : z' = (z' - ((PD.p : ℕ) : O) ^ σ₁ • ((W.φD T₂) ^ 1) (W.map F n₁)) +
          ((PD.p : ℕ) : O) ^ σ₁ • ((W.φD T₂) ^ 1) (W.map F n₁) := by abel
      rw [e, smul_add, osmul_comm W T₂]
      refine (W.N T₂).add_mem (pullJ_Q W T₂ hM₂ hz'P) ?_
      rw [← algebraMap_smul (LetA O n), pow_one]
      exact (W.N T₂).smul_mem _ (hM₂ _ hFNl)
    have hk : (Formalism.MainNotions.LiftingTheory.qp W ^ Bn * 1) • z' ∈ W.N T₂ := by rw [mul_one]; exact hUQ T₂ _ hQz'
    obtain ⟨hTneg, hTpos⟩ := hTH hCA' hl 1 1 Bn σ₁ hTC T₂ hT₂ (c - 1) (W.map F n₁) z' hFN hFI hz' ζ
      (Bn + Bn) Bn 1 hk (Or.inl ⟨hζ, rfl⟩)
    have hlet : c - 1 + ((1 : ℕ) : ZMod n) = c := by push_cast; ring
    rw [hlet] at hTneg hTpos
    set C : T₂.V ⊗[Qp] BdR := (PD.p : LL) ^ σ₁ • ιV PD (LL := LL) (V := T₂.V)
      ((φVB PD (LL := LL) (V := T₂.V))^[1] (W.cmp T₂ ⟨W.map F n₁, hFN⟩)) with hCdef
    have hC : C = (PD.p : LL) ^ ((σ₁ : ℤ) + gG) • ιV PD (LL := LL) (V := T₂.V)
        (φVB PD (LL := LL) (V := T₂.V) ell) := by
      rw [hCdef, Function.iterate_one, ← hcmp, map_smul, map_smul, smul_smul, zpow_add₀ hp,
        zpow_natCast]

    set v : PowerSeries LL := W.lev c ζ (U : LetA O n) * u with hv
    have hv0 : constantCoeff v ≠ 0 := by
      rw [hv, map_mul]
      refine mul_ne_zero ?_ hu0
      exact (PowerSeries.isUnit_iff_constantCoeff.1 ((Units.isUnit U).map (W.lev c ζ))).ne_zero
    have hQq : W.Q = W.q := Q_eq_q W hs
    have hltqp : W.lev c ζ (Formalism.MainNotions.LiftingTheory.qp W) = X * v := by
      rw [hU, map_mul, hQq, hu, hv]; ring

    have hqFN : Formalism.MainNotions.LiftingTheory.qp W ^ Bn • W.map F z₁ ∈ W.N T₂ := hUQ T₂ _ hB
    obtain ⟨mdd, hmdd⟩ := hddLB
    have hE1 : W.levN T₂ c ζ ⟨_, hqFN⟩ = smulS ((X * v) ^ Bn) dd := by
      have e : (⟨Formalism.MainNotions.LiftingTheory.qp W ^ Bn • W.map F z₁, hqFN⟩ : ↥(W.N T₂)) =
          ((U : LetA O n) ^ Bn) • ⟨W.Q ^ Bn • W.map F z₁, hB⟩ :=
        Subtype.ext (by
          show Formalism.MainNotions.LiftingTheory.qp W ^ Bn • W.map F z₁ = ((U : LetA O n) ^ Bn) • (W.Q ^ Bn • W.map F z₁)
          rw [hU, mul_pow, mul_smul])
      rw [e]
      have this : W.levN T₂ c ζ (((U : LetA O n) ^ Bn) • (⟨W.Q ^ Bn • W.map F z₁, hB⟩ : ↥(W.N T₂))) =
          smulS (W.lev c ζ ((U : LetA O n) ^ Bn)) (W.levN T₂ c ζ ⟨W.Q ^ Bn • W.map F z₁, hB⟩) :=
        funext fun k => W.levN_smul T₂ c ζ ((U : LetA O n) ^ Bn) ⟨W.Q ^ Bn • W.map F z₁, hB⟩ k
      rw [this, hdde, ← smulS_mul hmdd, map_pow, ← mul_pow, hv]
      congr 2
      ring

    have hp'N : Formalism.MainNotions.LiftingTheory.qp W ^ Bn • p' ∈ W.N T₂ := hUQ T₂ _ (pullJ_Q W T₂ hM₂ hp')
    have hfp : Formalism.MainNotions.CrystallineLiftingInputs.fMX W 1 Bn • (Formalism.MainNotions.LiftingTheory.qp W ^ Bn • p') ∈ W.N T₂ :=
      (W.N T₂).smul_mem _ hp'N
    have hsplit : (⟨Formalism.MainNotions.LiftingTheory.qp W ^ Bn • W.map F z₁, hqFN⟩ : ↥(W.N T₂)) =
        ⟨_, hk⟩ + ⟨_, hfp⟩ := by
      apply Subtype.ext
      show Formalism.MainNotions.LiftingTheory.qp W ^ Bn • W.map F z₁ = (Formalism.MainNotions.LiftingTheory.qp W ^ Bn * 1) • z' +
        Formalism.MainNotions.CrystallineLiftingInputs.fMX W 1 Bn • (Formalism.MainNotions.LiftingTheory.qp W ^ Bn • p')
      have e2 : W.map F z₁ = z' + Formalism.MainNotions.CrystallineLiftingInputs.fMX W 1 Bn • p' := by rw [← hnatE]; abel
      rw [e2, smul_add, mul_one, smul_smul, smul_smul, mul_comm]

    have hLBp : LB Bn (W.levN T₂ c ζ ⟨_, pullJ_Q W T₂ hM₂ hp'⟩) :=
      pullJ_LB W T₂ ζ hM₂ (hφN T₂ hT₂ c ζ hζ) hp' _
    have hR2 : LB (2 * Bn) (W.levN T₂ c ζ ⟨_, hfp⟩) := by
      have e1 : (⟨Formalism.MainNotions.CrystallineLiftingInputs.fMX W 1 Bn • (Formalism.MainNotions.LiftingTheory.qp W ^ Bn • p'), hfp⟩ : ↥(W.N T₂)) =
          (Formalism.MainNotions.CrystallineLiftingInputs.fMX W 1 Bn * (U : LetA O n) ^ Bn) • ⟨_, pullJ_Q W T₂ hM₂ hp'⟩ :=
        Subtype.ext (by
          show Formalism.MainNotions.CrystallineLiftingInputs.fMX W 1 Bn • (Formalism.MainNotions.LiftingTheory.qp W ^ Bn • p') =
            (Formalism.MainNotions.CrystallineLiftingInputs.fMX W 1 Bn * (U : LetA O n) ^ Bn) • (W.Q ^ Bn • p')
          simp only [hU, mul_pow, mul_smul])
      rw [e1]
      have this : W.levN T₂ c ζ ((Formalism.MainNotions.CrystallineLiftingInputs.fMX W 1 Bn * (U : LetA O n) ^ Bn) •
          (⟨_, pullJ_Q W T₂ hM₂ hp'⟩ : ↥(W.N T₂))) =
          smulS (W.lev c ζ (Formalism.MainNotions.CrystallineLiftingInputs.fMX W 1 Bn * (U : LetA O n) ^ Bn))
            (W.levN T₂ c ζ ⟨_, pullJ_Q W T₂ hM₂ hp'⟩) :=
        funext fun k => W.levN_smul T₂ c ζ _ _ k
      rw [this]
      have hlf : W.lev c ζ (Formalism.MainNotions.CrystallineLiftingInputs.fMX W 1 Bn * (U : LetA O n) ^ Bn) =
          X ^ Bn * (W.lev c ζ W.π₀ * v ^ Bn * W.lev c ζ (U : LetA O n) ^ Bn) := by
        rw [Formalism.MainNotions.CrystallineLiftingInputs.fMX, map_mul, map_mul, map_pow, map_pow, hltqp, pow_one, map_pow]; ring
      rw [hlf, smulS_mul hLBp, smulS_X_pow (LB_smulS hLBp _)]
      intro k hk'
      exact LB_smulS hLBp _ (k - Bn) (by omega)

    have hR1 : LB (2 * Bn) (W.levN T₂ c ζ ⟨_, hk⟩ - smulS ((X * v) ^ Bn) (del0 C)) := by
      intro r hr
      simp only [Pi.sub_apply]
      by_cases hr0 : r < 0
      · rw [hTneg r hr0, LB_smulS (lowerBound_delta_zero C) _ r hr0, sub_self]
      · obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' := ⟨r.toNat, by omega⟩
        rw [hTpos r' (by omega), smulSeries_delta_zero, mul_one, map_pow, hltqp, sub_self]
    have hkey : LB (2 * Bn) (smulS ((X * v) ^ Bn) (dd - del0 C)) := by
      rw [smulS_sub (LB_mono hmdd (min_le_left mdd 0)) (LB_mono (lowerBound_delta_zero C) (min_le_right mdd 0)),
        ← hE1, hsplit, map_add]
      have := LB_add hR1 hR2
      convert this using 1
      abel
    have hdiff := LB_of_mul (LB_sub (LB_mono hmdd (min_le_left mdd 0))
      (LB_mono (lowerBound_delta_zero C) (min_le_right mdd 0))) v hv0 Bn hkey
    refine ⟨fun i hi hi0 => ?_, ?_, ?_⟩
    · have := hdiff i hi
      simp only [Pi.sub_apply, del0, hi0, if_false, sub_zero] at this
      exact this
    · have hηb := rk_eta_lt W hset c
      have hB1 : 1 ≤ Bn := by omega
      have := hdiff 0 (by omega)
      simp only [Pi.sub_apply, del0, if_true, sub_eq_zero] at this
      rw [this, hC]
    · have hζ' : IsPrimitiveRoot ζ (PD.p ^ (0 + 1)) := by rwa [zero_add, pow_one]
      have hLv := (hLev T₂ hT₂ c 0 ζ hζ').1
      refine vals_of_div hmdd u hu0 Bn hdde.symm (Formalism.MainNotions.DeltaInvariantLattices.ιDi W T₂ c) fun k => ?_
      have h := hLv ⟨W.Q ^ Bn • W.map F z₁, hB⟩ k
      rw [Formalism.MainNotions.UnusedSlot80.LevR.filLev_zero] at h
      exact (Submodule.mem_inf.1 h).1
end Formalism.MainNotions.N.Pv.LocalLengthBound
