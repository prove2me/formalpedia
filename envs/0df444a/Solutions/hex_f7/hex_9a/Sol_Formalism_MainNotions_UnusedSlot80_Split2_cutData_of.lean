-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Split2.cutData_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:04:41.281563+00:00
-- url     : https://prove2.me/submissions/97b9fc79-1bf9-4705-bb1b-1cd1ae523da4

import Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_0d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CancelUnitMulUniformizerPow
import Theorems.hex_15.hex_fc.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_good_iff
import Theorems.hex_69.hex_c3.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_goodZ_map
import Theorems.hex_17.hex_15.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_goodZ_comb
import Theorems.hex_6a.hex_28.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_tauZ_exists
import Theorems.hex_b3.hex_00.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split2_sum__inv_dea3a71b54bd
import Theorems.hex_16.hex_48.Thm_Formalism_MainNotions_UnusedSlot80_Split2_uniformizer_isUnit_etale
import Theorems.hex_20.hex_22.Thm_Formalism_MainNotions_UnusedSlot80_Split2_cancel_unit_mul_uniformizer_pow
import Theorems.hex_fa.hex_60.Thm_Formalism_MainNotions_UnusedSlot80_Split2_win_ext
import Theorems.hex_1f.hex_16.Thm_Formalism_MainNotions_UnusedSlot80_Split2_lin3
import Theorems.hex_cb.hex_0c.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split2___letE_a933706bddad
import Theorems.hex_ea.hex_67.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split2__D_letE_6991d08d6864
import Theorems.hex_10.hex_96.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split2__D_lA_66432d025020
import Theorems.hex_c8.hex_ff.Thm_Formalism_MainNotions_UnusedSlot80_Split2_letE_of_Nl
import Theorems.hex_a2.hex_00.Thm_Formalism_MainNotions_UnusedSlot80_Split2_N_of_Nl
import Theorems.hex_2e.hex_df.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split2__D_Nl_8b99356b860a
import Theorems.hex_e3.hex_75.Thm_Formalism_MainNotions_UnusedSlot80_Split2_lift_avg
import Theorems.hex_f3.hex_d1.Thm_Formalism_MainNotions_UnusedSlot80_Split2_pp_pull
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_00.hex_89.Thm_Formalism_MainNotions_LiftingTheory_frame_p9A
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_36.hex_fd.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_win_sub
import Theorems.hex_c9.hex_50.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_M_pos
import Theorems.hex_e1.hex_45.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_letter
import Theorems.hex_10.hex_8f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_map
import Theorems.hex_1f.hex_63.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_phi
import Theorems.hex_8c.hex_1e.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_smul
import Theorems.hex_b1.hex_2b.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_arith_M
import Theorems.hex_b7.hex_30.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_arith_h
import Theorems.hex_02.hex_34.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_ctx_of
import Theorems.hex_ab.hex_ab.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_lA_pow_smul
import Theorems.hex_42.hex_00.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_map
import Theorems.hex_3c.hex_18.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_neg
import Theorems.hex_8e.hex_94.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_jumpsLe_of_win
import Theorems.hex_27.hex_c7.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lA_mem
import Theorems.hex_0d.hex_77.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_mapA_smul
import Theorems.hex_ad.hex_9d.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_mem_Pp_of_inMultiple
import Theorems.hex_99.hex_81.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_mkTr
import Theorems.hex_32.hex_65.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_solData
import Theorems.hex_33.hex_8d.Thm_Formalism_MainNotions_UnusedSlot80_SatPW_satPCore_of
import Theorems.hex_dc.hex_81.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_one
import Theorems.hex_1a.hex_55.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_unit
import Theorems.hex_64.hex_dc.Thm_Formalism_MainNotions_UnusedSlot80_Split_Pp_letter
import Theorems.hex_69.hex_f0.Thm_Formalism_MainNotions_UnusedSlot80_Split_arith_h
import Theorems.hex_09.hex_dd.Thm_Formalism_MainNotions_UnusedSlot80_Split_jumpsLe_of_win
import Theorems.hex_76.hex_39.Thm_Formalism_MainNotions_UnusedSlot80_Split_lA_pow_smul
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_33.hex_db.Thm_Formalism_WachCohomologyFacts_LaurentOrder_inj
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_68.hex_40.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow___2514f0850fd6
import Theorems.hex_7b.hex_23.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow_letter_b4da422a7ba6
import Theorems.hex_f6.hex_7d.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_ps_mem_A__f9d601f1e702
import Theorems.hex_6b.hex_24.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_letter_36a932d20617
import Theorems.hex_5a.hex_60.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_lsmul_e56052db91e0
import Theorems.hex_8b.hex_ab.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_of_ed612b93d57c
import Theorems.hex_06.hex_e6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_smul_a2c92e7149f4
import Theorems.hex_43.hex_3f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_sub_7d8f4ee5fff6
import Theorems.hex_0c.hex_a3.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_Pp___d84af73789ac
import Theorems.hex_48.hex_55.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2____pow_17f41cde73b2
import Theorems.hex_32.hex_53.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2___lsmul_4ceb4910f2ae
import Theorems.hex_1f.hex_0f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_map__pow_c5b715685b4b
import Theorems.hex_6e.hex_4b.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split_InFN__pow_23ebe3656539
import Theorems.hex_e0.hex_5a.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split_Pp___7ef3f470b771
import Theorems.hex_d2.hex_17.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split_Pp__pow_73ca24d15f58
import Theorems.hex_a8.hex_b7.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split__A_pow_lA_2954776e8f68
import Theorems.hex_70.hex_5b.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split____pow_ac0d9041fc1d
import Theorems.hex_d9.hex_ce.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split_map__pow_7a18b13bed1a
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Split2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.Split2
theorem _root_.solution [NeZero n] [IsDomain O] (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x)
    (hone : IsCrys PD W.one.ρ ∧ ∀ (τ : K →ₐ[Qp] LL) (a : ℤ), IsJumpV PD W.one.ρ τ a → a = 0)
    (hΔu : Formalism.MainNotions.LiftingTheory.CaseA W → IsUnit ((W.DelF.card : ℕ) : O))
    (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (h6 : Formalism.MainNotions.DeltaInvariantLattices.WachSaturationExactness W) (hH : Formalism.MainNotions.LiftingTheory.coreH W)
    (hTr : Formalism.MainNotions.LiftingTheory.coreTr W) (hJ : Formalism.MainNotions.LiftingTheory.coreJumps PD LL O) (hF1 : FirstWachFiltration W)
    (hRel : RelayCore W) (hArc : ArcCore W) (hEx : Split.DDExact W) (hWX : Formalism.MainNotions.LiftingTheory.coreWX W) :
    Split.CutData W := by
  intro hCA h5 A hA T₂ Y ι π hT₂ hY hses rr hK e heN heSpan heφ heγ b
  have hT₂c : IsCrys PD T₂.ρ := hT₂.1
  have hl : 2 ≤ PD.p := PD.hp.two_le
  obtain ⟨hπι, hinjι, hmid⟩ := hEx T₂ Y ι π hT₂c hY hses
  have inj : ∀ x x' : W.DD T₂, W.map ι x = W.map ι x' → x = x' := fun x x' h =>
    sub_eq_zero.1 (hinjι _ (by rw [map_sub, h, sub_self]))
  have h6d : ∀ x : W.DD T₂, W.map ι x ∈ W.N Y → x ∈ W.N T₂ :=
    (h6.2.2 T₂ Y W.one ι π hT₂c hY hone.1 hses).2.2.2.1
  have hR9Y := Formalism.MainNotions.LiftingTheory.frame_p9A W h9 hCA Y hY
  have hR9 := Formalism.MainNotions.LiftingTheory.frame_p9A W h9 hCA T₂ hT₂c
  have hu := uniformizer_isUnit_etale W hR9Y.1.2.2.1
  have hπ : W.π₀ ∈ W.AΔ := hR9Y.1.1
  have hWY : Win W A Y := win_ext W A hJ hone hT₂ hY hses
  have hM : 2 * A.G₀ ≤ (PD.p - 1) * A.M PD.p := Relay2.arith_M PD.p A.G₀ A.h hl hA.2.2.2.2.2.1
  have hlt : A.h < (PD.p - 1) * A.M PD.p := Split.arith_h PD.p A.h hl
  have hJ2 := Split.jumpsLe_of_win W A hA T₂ hT₂
  have hF1a := ((hF1 hCA A.h (A.M PD.p) hlt).1 T₂ hT₂c hJ2).1
  have hq : qA W ∈ W.AΔ := W.AΔ.add_mem hπ (W.AΔ.natCast_mem _)
  have hγι : ∀ z : W.DD T₂, W.map ι (W.γ T₂ z) = W.γ Y (W.map ι z) := fun z => W.map_γ ι W.gam z
  have hγπ : ∀ z : W.DD Y, W.map π (W.γ Y z) = W.γ W.one (W.map π z) := fun z => W.map_γ π W.gam z
  have hCY := Relay2.ctx_of W hinj hO2 h9 hH hTr hCA Y hY
  have hC := Relay2.ctx_of W hinj hO2 h9 hH hTr hCA T₂ hT₂c

  have pull : ∀ (k : ℕ) (y : W.DD Y) (i : ZMod n), y ∈ W.NΔ Y → (letE i : LetA O n) • y = y →
      W.map π (W.π₀ ^ k • y) = 0 → ∃ m, Formalism.MainNotions.LiftingTheory.InNΔi W T₂ i m ∧ W.map ι m = y := by
    intro k y i hy hyi h0
    rw [Relay2.mapA_smul] at h0
    obtain ⟨m, hm⟩ := hmid y (cancel_unit_mul_uniformizer_pow W hu W.one k h0)
    have hmN : m ∈ W.N T₂ := h6d m (by rw [hm]; exact hy.1)
    refine ⟨m, Relay2.InNΔi_of W T₂ i ⟨hmN, fun δ hδ => inj _ _ ?_⟩ (inj _ _ ?_), hm⟩
    · rw [W.map_γ, hm, hy.2 δ hδ]
    · rw [Relay2.mapA_smul, hm, hyi]

  have hSP := SatPW.satPCore_of W hinj h9
  have hpull : ∀ c ∈ A.cuts, ∀ (e' : ℕ) (z : W.DD T₂), W.map ι z ∈ Pp W Y c e' → z ∈ Pp W T₂ c e' := by
    intro c hc e' z hz
    have hy0N : (letE c : LetA O n) • e ∈ W.Nl W.one c := ⟨e, heN, rfl⟩
    have hy0Δ : ∀ g, W.γD W.one g ((letE c : LetA O n) • e) = (letE c : LetA O n) • e := fun g => by
      rw [γD_letE, heγ]

    obtain ⟨z₁, hz₁N, hz₁π⟩ := hK c hc _ hy0N (fun δ _ => hy0Δ δ)
    rw [LinearMap.restrictScalars_apply] at hz₁π
    obtain ⟨y₁, hy₁, hy₁π⟩ := lift_avg W (hΔu hCA) π c hz₁N hz₁π (fun δ _ => by
      rw [γD_smulA, hy0Δ]; simp [Formalism.MainNotions.LiftingTheory.lp])
    have h1 := pp_pull W hinj hone.1 hY hmid hinjι hπι h6d heSpan heφ heγ c
      (W.AΔ.pow_mem (Relay2.lA_mem W) rr) hy₁ hy₁π e' z hz
    rw [Split.φA_pow_lA] at h1

    have hJY : Formalism.MainNotions.LiftingTheory.JumpsLet W Y (fun i => PhiPowers.Mw A.G₀ A.S A.η (A.ty i))
        (fun i => PhiPowers.Hw A.G₀ A.S A.η (A.ty i)) := fun i τ hτ a ha =>
      PhiPowers.win_sub A.G₀ A.S A.η (A.ty i) (hA.2.2.2.2.1 i) (hWY.2 i τ hτ a ha)
    obtain ⟨z₂, hz₂N, hz₂π⟩ := hWX Y W.one π _ _ ⟨hY, hone.1, hses.2.2.1⟩ hJY c _ hy0N
    rw [LinearMap.restrictScalars_apply] at hz₂π
    set H := Formalism.MainNotions.LiftingTheory.Hmax n (fun i => PhiPowers.Mw A.G₀ A.S A.η (A.ty i))
      (fun i => PhiPowers.Hw A.G₀ A.S A.η (A.ty i)) with hHdef
    have hX : W.X = letπ := by simp [LocWach.X, hCA.2.1]
    obtain ⟨wu, hwu⟩ := hR9Y.1.2.2.1
    have hHle : H ≤ (PD.p - 1) * H := Nat.le_mul_of_pos_left H (by omega)
    have hπ₀H : W.π₀ ^ H = ((wu : LetA O n) ^ H * letπ ^ ((PD.p - 1) * H - H)) * W.X ^ H := by
      rw [hX, hwu, mul_pow, ← pow_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hHle]
    have hz₂' : W.map π (((wu : LetA O n) ^ H * letπ ^ ((PD.p - 1) * H - H)) • z₂) =
        W.π₀ ^ H • ((letE c : LetA O n) • e) := by
      rw [Relay2.mapA_smul, hz₂π, smul_smul, ← hπ₀H]
    obtain ⟨y₂, hy₂, hy₂π⟩ := lift_avg W (hΔu hCA) π c ((W.Nl Y c).smul_mem _ hz₂N) hz₂'
      (fun δ hδ => by rw [γD_smulA, hy0Δ, (W.AΔ.pow_mem hπ H) δ hδ])
    have h2 := pp_pull W hinj hone.1 hY hmid hinjι hπι h6d heSpan heφ heγ c
      (W.AΔ.pow_mem hπ H) hy₂ hy₂π e' z hz

    obtain ⟨u, -, u', hu'Δ, huu', hTr2⟩ := (hTr hCA).2.1 e' H
    have hf' : W.π₀ ^ H * ∏ k ∈ Finset.range e', Formalism.MainNotions.LiftingTheory.pk W k ^ ((PD.p - 1) * H) ∈ PiPs W := by
      refine Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.subset_closure (Set.mem_insert _ _)) _)
        (Submonoid.prod_mem _ fun k _ => Submonoid.pow_mem _ ?_ _)
      exact Submonoid.subset_closure (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
    have hfx : InFP W T₂ c e' 1
        ((W.π₀ ^ H * ∏ k ∈ Finset.range e', Formalism.MainNotions.LiftingTheory.pk W k ^ ((PD.p - 1) * H)) • z) := by
      refine ⟨_, ?_, (one_smul _ _).symm⟩
      have e1 : u' • ((W.φA ^ e') (W.π₀ ^ H) • z) =
          (W.π₀ ^ H * ∏ k ∈ Finset.range e', Formalism.MainNotions.LiftingTheory.pk W k ^ ((PD.p - 1) * H)) • z := by
        rw [map_pow, hTr2, smul_smul]
        congr 1
        linear_combination (W.π₀ ^ H * ∏ k ∈ Finset.range e', Formalism.MainNotions.LiftingTheory.pk W k ^ ((PD.p - 1) * H)) * huu'
      rw [← e1]
      exact Relay2.Pp_smul W T₂ c e' hu'Δ _ h2
    obtain ⟨y, hy, hyz⟩ := hSP hCA T₂ c e' 1 _ hT₂c (Submonoid.one_mem _) hf' z hfx
      ⟨rr, lA W ^ rr • z, h1, (one_smul _ _).symm⟩
    rw [hyz, one_smul]
    exact hy

  have hloc : ∀ c : ZMod n, ∃ (x : W.DD Y) (u' τ m : W.DD T₂), c ∈ A.cuts →
      (Formalism.MainNotions.LiftingTheory.InNΔi W Y c x ∧
        W.map π x = (b * ((PD.p : ℕ) : O) ^ rr) • ((letE c : LetA O n) • e)) ∧
      Formalism.MainNotions.LiftingTheory.InNΔi W T₂ c u' ∧ W.map ι (W.π₀ • u') = W.γ Y x - x ∧
      InFP W T₂ c A.j W.π₀ τ ∧
      Relay2.GoodZ W T₂ c A.j (2 * A.G₀) (A.M PD.p) (A.σ PD.p) (W.π₀ • u') τ ∧
      Formalism.MainNotions.LiftingTheory.InNΔi W T₂ (c + (A.j : ZMod n)) m ∧
      W.γ Y (lA W ^ A.σ PD.p • ((W.φD Y) ^ A.j) x - W.map ι τ) -
          (lA W ^ A.σ PD.p • ((W.φD Y) ^ A.j) x - W.map ι τ) = W.map ι (W.π₀ ^ A.M PD.p • m) := by
    intro c
    by_cases hc : c ∈ A.cuts
    swap
    · exact ⟨0, 0, 0, 0, fun h => absurd h hc⟩

    have hy0N : (letE c : LetA O n) • e ∈ W.Nl W.one c := ⟨e, heN, rfl⟩
    have hy0Δ : ∀ g, W.γD W.one g ((letE c : LetA O n) • e) = (letE c : LetA O n) • e := fun g => by
      rw [γD_letE, heγ]
    obtain ⟨x', hx'N, hx'π⟩ := hK c hc _ hy0N (fun δ _ => hy0Δ δ)
    rw [LinearMap.restrictScalars_apply] at hx'π
    set s : W.DD Y := ∑ g ∈ W.DelF, W.γD Y g x' with hs
    set r : O := b * (((hΔu hCA).unit⁻¹ : Oˣ) : O) with hr
    set x : W.DD Y := r • s with hxdef
    have hsNl : s ∈ W.Nl Y c := Submodule.sum_mem _ fun g _ => γD_Nl W g hx'N
    have hxNl : x ∈ W.Nl Y c := (W.Nl Y c).smul_of_tower_mem r hsNl
    have hxΔ : ∀ δ ∈ W.DelF, W.γD Y δ x = x := fun δ hδ => by
      rw [hxdef, map_smul, sumΔ_inv W Y x' δ hδ]
    have hxNΔ : x ∈ W.NΔ Y := ⟨N_of_Nl W hxNl, hxΔ⟩
    have hxi : Formalism.MainNotions.LiftingTheory.InNΔi W Y c x := ⟨hxNΔ, hxNl⟩
    have hxc : (letE c : LetA O n) • x = x := letE_of_Nl W hxNl
    have hxπ : W.map π x = (b * ((PD.p : ℕ) : O) ^ rr) • ((letE c : LetA O n) • e) := by
      have h1 : ∀ g ∈ W.DelF, W.map π (W.γD Y g x') =
          Formalism.MainNotions.LiftingTheory.lp W rr • ((letE c : LetA O n) • e) := fun g _ => by
        rw [W.map_γ, hx'π, γD_smulA, hy0Δ]
        simp [Formalism.MainNotions.LiftingTheory.lp]
      rw [hxdef, LinearMap.map_smul_of_tower, hs, map_sum, Finset.sum_congr rfl h1, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul O, smul_smul, show Formalism.MainNotions.LiftingTheory.lp W rr = lA W ^ rr from rfl,
        Split.lA_pow_smul, smul_smul]
      congr 1
      have hcu : (((hΔu hCA).unit⁻¹ : Oˣ) : O) * ((W.DelF.card : ℕ) : O) = 1 :=
        (hΔu hCA).val_inv_mul
      linear_combination (b * ((PD.p : ℕ) : O) ^ rr) * hcu

    obtain ⟨x'', hx''N, hx''⟩ := hR9Y.2.2 x hxNΔ
    have hx''c : (letE c : LetA O n) • x'' = x'' := by
      have h0 : W.π₀ ^ 1 • ((letE c : LetA O n) • x'' - x'') = 0 := by
        rw [pow_one, smul_sub, smul_comm, ← hx'', smul_sub, ← γ_letE, hxc, sub_self]
      exact sub_eq_zero.1 (cancel_unit_mul_uniformizer_pow W hu Y 1 h0)
    have hπx : W.γ W.one (W.map π x) = W.map π x := by
      rw [hxπ, map_smul, γ_letE]
      congr 1
      show (letE c : LetA O n) • W.γD W.one W.gam e = _
      rw [heγ]
    obtain ⟨u', hu'i, hu'⟩ := pull 1 x'' c hx''N hx''c (by
      rw [pow_one, ← hx'', map_sub, hγπ, hπx, sub_self])
    have hu'x : W.map ι (W.π₀ • u') = W.γ Y x - x := by
      rw [Relay2.mapA_smul, hu', hx'']

    obtain ⟨d, bb, cf, hbb, hsol, hc0, hbd⟩ := Relay2.solData W T₂ c hR9.2 (hH hCA T₂ hT₂c c).2.2.1
      (W.π₀ • u') ⟨u', hu'i, rfl⟩
    obtain ⟨τ, hτ, hG⟩ := Relay2.tauZ_exists W T₂ hC hR9.1 hCA.2.2 A hA.2.1 c (W.π₀ • u') bb cf hbb
      hsol hc0 hbd (hH hCA T₂ hT₂c c).2.2.2.1

    have hGY : Relay2.Good W Y c A.j (2 * A.G₀) (A.M PD.p) (A.σ PD.p) x (W.map ι τ) := by
      have := Relay2.goodZ_map W ι hT₂c hY c A.j _ _ _ hG
      rw [hu'x] at this
      exact this
    have hτY : InFP W Y c A.j W.π₀ (W.map ι τ) := Relay2.inMultiple_map W ι hT₂c hY c A.j _ hτ
    have hx''i : Formalism.MainNotions.LiftingTheory.InNΔi W Y c x'' := Relay2.InNΔi_of W Y c hx''N hx''c
    have hTrY := Relay2.mkTr W hinj hO2 h9 hH hTr hCA Y hY A hM c ⟨x'', hx''i, hx''⟩ hτY hGY
    have hIx : InI W Y c x := ⟨hxc, hxΔ, ⟨x'', hx''N, hx''c, hx''⟩⟩
    have hcl := (((hRel hCA h5 A hA c hc).1 Y hWY).2.1 x hIx).2.2.1 (W.map ι τ) hTrY
    obtain ⟨y', hy'N, hy'c, hy'⟩ := hcl

    have hfix : W.γ W.one (W.map π (lA W ^ A.σ PD.p • ((W.φD Y) ^ A.j) x - W.map ι τ)) =
        W.map π (lA W ^ A.σ PD.p • ((W.φD Y) ^ A.j) x - W.map ι τ) := by
      rw [map_sub, hπι, sub_zero, Relay2.mapA_smul, Relay2.map_φpow, Relay2.γ_lsmul, Split.γ_φpow,
        hπx]
    obtain ⟨m, hmi, hm⟩ := pull (A.M PD.p) y' (c + (A.j : ZMod n)) hy'N hy'c (by
      rw [← hy', map_sub, hγπ, hfix, sub_self])
    exact ⟨x, u', τ, m, fun _ => ⟨⟨hxi, hxπ⟩, hu'i, hu'x, hτ, hG, hmi, by
      rw [hy', ← hm, Relay2.mapA_smul]⟩⟩
  choose x u' τ m hL using hloc
  have hXP : ∀ c ∈ A.cuts, Split.xsh W A ι x τ c ∈ Pp W Y c A.j := fun c hc =>
    (Pp W Y c A.j).sub_mem (Relay2.Pp_smul W Y c A.j (W.AΔ.pow_mem (Relay2.lA_mem W) _) _
      (Relay2.Pp_phi W Y c A.j (hL c hc).1.1))
      (Relay2.Pp_map W ι hT₂c hY c A.j _ (Relay2.mem_Pp_of_inMultiple W T₂ c A.j hπ (hL c hc).2.2.2.1))
  refine ⟨x, τ, m, fun c hc => ?_⟩
  obtain ⟨⟨hxi, hxπ⟩, hu'i, hu'x, hτ, hG, hmi, hγX⟩ := hL c hc
  refine ⟨hxi.2, hxπ, hXP c hc, Relay2.Pp_Δ W Y c A.j _ (hXP c hc), hmi.1, hγX, fun w hw => ?_⟩
  set c' : ZMod n := c - ((A.len c : ℕ) : ZMod n) with hc'def
  have hc' : c' ∈ A.cuts := (hA.2.2.1 c hc).2.2.1
  have hjl : A.j ≤ A.len c := hA.2.2.2.1 c hc
  obtain ⟨-, -, -, -, -, hmi', hγX'⟩ := hL c' hc'
  have hX' := hXP c' hc'
  have hidx : c' + (A.j : ZMod n) + ((A.len c - A.j : ℕ) : ZMod n) = c := by
    rw [hc'def, Nat.cast_sub hjl]; ring
  have hXl := Relay2.Pp_letter W Y c' A.j _ hX'
  have hφXl : (letE c : LetA O n) • ((W.φD Y) ^ (A.len c - A.j)) (Split.xsh W A ι x τ c') =
      ((W.φD Y) ^ (A.len c - A.j)) (Split.xsh W A ι x τ c') := by
    have := PhiPowers.φD_pow_letter W Y (c' + (A.j : ZMod n)) _ hXl (A.len c - A.j)
    rwa [hidx] at this
  have hxc : (letE c : LetA O n) • x c = x c := Relay2.InNΔi_letter W Y c hxi

  have hwc : (letE c : LetA O n) • w = w := inj _ _ (by
    rw [Relay2.mapA_smul, hw, smul_sub, hφXl, smul_comm (letE c : LetA O n) (lA W ^ A.σ PD.p), hxc])
  have hXΔ' := Relay2.Pp_Δ W Y c' A.j _ hX'
  have hwΔ : ∀ δ ∈ W.DelF, W.γD T₂ δ w = w := fun δ hδ => inj _ _ (by
    rw [W.map_γ, hw, map_sub, PhiPowers.φD_pow_Δ W Y hXΔ' (A.len c - A.j) δ hδ, γD_lA, hxi.1.2 δ hδ])

  have e1 : W.map ι (W.γ T₂ w - w) = W.γ Y (W.map ι w) - W.map ι w := by rw [map_sub, hγι]
  have e2 : W.map ι (((W.φD T₂) ^ (A.len c - A.j)) (W.π₀ ^ A.M PD.p • m c') -
        lA W ^ A.σ PD.p • (W.π₀ • u' c)) =
      ((W.φD Y) ^ (A.len c - A.j)) (W.γ Y (Split.xsh W A ι x τ c') - Split.xsh W A ι x τ c') -
        lA W ^ A.σ PD.p • (W.γ Y (x c) - x c) := by
    rw [map_sub, Relay2.map_φpow, Relay2.mapA_smul W ι (lA W ^ A.σ PD.p), hu'x]
    congr 2
    exact hγX'.symm
  have e3 : W.γ Y (W.map ι w) - W.map ι w =
      ((W.φD Y) ^ (A.len c - A.j)) (W.γ Y (Split.xsh W A ι x τ c') - Split.xsh W A ι x τ c') -
        lA W ^ A.σ PD.p • (W.γ Y (x c) - x c) := by
    rw [hw, map_sub (W.γ Y), Split.γ_φpow, Relay2.γ_lsmul, map_sub ((W.φD Y) ^ (A.len c - A.j)), smul_sub]
    abel
  have hγw : W.γ T₂ w - w = ((W.φD T₂) ^ (A.len c - A.j)) (W.π₀ ^ A.M PD.p • m c') -
      lA W ^ A.σ PD.p • (W.π₀ • u' c) := inj _ _ (e1.trans (e3.trans e2.symm))
  obtain ⟨y'', hy''N, hy''⟩ := Split.InFN_φpow W T₂ (A.M PD.p) hq hF1a hmi'.1 (A.len c - A.j)
  have hml : (letE (c' + (A.j : ZMod n)) : LetA O n) • (W.π₀ ^ A.M PD.p • m c') =
      W.π₀ ^ A.M PD.p • m c' := by
    rw [smul_comm, Relay2.InNΔi_letter W T₂ _ hmi']
  have hφml := PhiPowers.φD_pow_letter W T₂ _ _ hml (A.len c - A.j)
  rw [hidx, hy''] at hφml
  have hy''c : (letE c : LetA O n) • y'' = y'' := by
    have h0 : W.π₀ ^ A.M PD.p • ((letE c : LetA O n) • y'' - y'') = 0 := by
      rw [smul_sub, smul_comm, hφml, sub_self]
    exact sub_eq_zero.1 (cancel_unit_mul_uniformizer_pow W hu T₂ _ h0)
  have hy''i : Formalism.MainNotions.LiftingTheory.InNΔi W T₂ c y'' := Relay2.InNΔi_of W T₂ c hy''N hy''c
  obtain ⟨M', hM'⟩ : ∃ M', A.M PD.p = M' + 1 := ⟨A.M PD.p - 1, by have := Relay2.M_pos A PD.p; omega⟩
  set z₀ : W.DD T₂ := W.π₀ ^ M' • y'' - lA W ^ A.σ PD.p • u' c with hz₀
  have hz₀i : Formalism.MainNotions.LiftingTheory.InNΔi W T₂ c z₀ :=
    Relay2.InNΔi_sub W T₂ c (Relay2.InNΔi_smul W T₂ c (W.AΔ.pow_mem hπ _) hy''i)
      (Relay2.InNΔi_lsmul W T₂ c _ hu'i)
  have hγw' : W.γ T₂ w - w = W.π₀ • z₀ := by
    rw [hγw, hy'', hM', hz₀]
    exact lin3 _ _ _ _ _ _
  have hIw : InI W T₂ c w := ⟨hwc, hwΔ, ⟨z₀, hz₀i.1, Relay2.InNΔi_letter W T₂ c hz₀i, hγw'⟩⟩

  have hΛ : abelian₂ W A c (A.len c) ∈ W.AΔ :=
    W.AΔ.prod_mem fun s _ => W.AΔ.pow_mem (PhiPowers.ps_mem_AΔ W hπ s) _
  have hAr := hArc hCA h5 A hA c hc (A.len c) hjl le_rfl
  dsimp only at hAr
  have hca : c - ((A.len c : ℕ) : ZMod n) + ((A.len c : ℕ) : ZMod n) = c := sub_add_cancel _ _
  rw [hca] at hAr
  have hΛx : abelian₂ W A c (A.len c) • x c ∈ Pp W Y c' (A.len c) := by
    obtain ⟨y, hy, hyeq⟩ := (hAr.2 Y hWY).2.1 (x c) ⟨x c, hxi.1, hxc, (one_smul _ _).symm⟩
    rw [hyeq, one_smul]; exact hy
  have hφX : ((W.φD Y) ^ (A.len c - A.j)) (Split.xsh W A ι x τ c') ∈ Pp W Y c' (A.len c) := by
    have := Split.Pp_φpow W Y c' A.j (A.len c - A.j) hX'
    rwa [Nat.add_sub_cancel' hjl] at this
  have hιΛw : W.map ι (abelian₂ W A c (A.len c) • w) ∈ Pp W Y c' (A.len c) := by
    rw [Relay2.mapA_smul, hw, smul_sub, smul_comm (abelian₂ W A c (A.len c)) (lA W ^ A.σ PD.p)]
    exact (Pp W Y c' (A.len c)).sub_mem (Relay2.Pp_smul W Y c' _ hΛ _ hφX)
      (Relay2.Pp_smul W Y c' _ (W.AΔ.pow_mem (Relay2.lA_mem W) _) _ hΛx)
  have hPw : InFP W T₂ c' (A.len c) 1 (abelian₂ W A c (A.len c) • w) :=
    ⟨_, hpull c' hc' (A.len c) _ hιΛw, (one_smul _ _).symm⟩

  have hGw : Relay2.Good W T₂ c A.j (2 * A.G₀) (A.M PD.p) (A.σ PD.p) w (-(lA W ^ A.σ PD.p • τ c)) :=
    (Relay2.good_iff W T₂ c _ _ _ _ w _).2 (Relay2.goodZ_comb W T₂ c A.j _ _ _ hG hy''i (by rw [hγw, hy'']))
  have hτw : InFP W T₂ c A.j W.π₀ (-(lA W ^ A.σ PD.p • τ c)) :=
    Relay2.inMultiple_neg W T₂ c A.j _ (Relay2.inMultiple_lA_pow_smul W T₂ c A.j _ _ hτ)
  exact ⟨hIw, hPw, Relay2.mkTr W hinj hO2 h9 hH hTr hCA T₂ hT₂c A hM c ⟨z₀, hz₀i, hγw'⟩ hτw hGw⟩
end Formalism.MainNotions.UnusedSlot80.Split2
