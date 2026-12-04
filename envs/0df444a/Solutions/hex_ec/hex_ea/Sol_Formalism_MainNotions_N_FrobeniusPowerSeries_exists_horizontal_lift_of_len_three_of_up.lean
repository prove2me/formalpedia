-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.exists_horizontal_lift_of_len_three_of_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:17:15.549514+00:00
-- url     : https://prove2.me/submissions/4c0deee9-60ef-417c-a364-a5730c33541e

import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_63.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsPhiBridge
import Definitions.hex_e5.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_AcoordSumVecMul
import Definitions.hex_2e.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LemGBInImgIff
import Definitions.hex_6b.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCaseAOfP9
import Definitions.hex_52.hex_0a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCore
import Definitions.hex_ba.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthFourCostBound
import Definitions.hex_5b.hex_1d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsHorizontalLiftOfLenThreeOfUp
import Theorems.hex_5a.hex_30.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthFourSecond_mem_span_of_coeff
import Theorems.hex_24.hex_5b.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthFourSecond_dvO_eq_sum
import Theorems.hex_af.hex_03.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthFourSecond_dv_shift
import Theorems.hex_3d.hex_1c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthFourSecond_dvO_shift
import Theorems.hex_b2.hex_f5.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthFourSecond_dvO_single
import Theorems.hex_61.hex_3e.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthFourSecond_filS_mono
import Theorems.hex_43.hex_1b.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthFourSecond_filS_shift
import Theorems.hex_4c.hex_03.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthFourSecond_filS_unshift
import Theorems.hex_51.hex_2f.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthFourSecond_repVV_smulA
import Theorems.hex_11.hex_46.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthFourSecond_cst_sub
import Theorems.hex_03.hex_2a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthFourSecond_cst_zero
import Theorems.hex_69.hex_0f.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthFourSecond_cst_sum
import Theorems.hex_22.hex_de.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthFourSecond_cst_letter_inj
import Theorems.hex_f0.hex_c6.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthFourSecond_letter_rep
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_ea.hex_e4.Thm_Formalism_ExponentWindows_TwoDown_cst_sub
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_48.hex_93.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_isUnit_qA
import Theorems.hex_2d.hex_31.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_p_ne_zero
import Theorems.hex_1f.hex_8a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_qA_mem
import Theorems.hex_19.hex_66.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_ringData_of_caseA_of_p9
import Theorems.hex_b3.hex_d0.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiBridge_cst_C
import Theorems.hex_e6.hex_38.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiBridge_cst_mem
import Theorems.hex_9a.hex_e6.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiBridge_cst_mul
import Theorems.hex_69.hex_27.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiBridge_cst_pow
import Theorems.hex_c4.hex_c9.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiBridge_lA_eq
import Theorems.hex_86.hex_10.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiBridge_qA_eq
import Theorems.hex_89.hex_56.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_RepVV_add
import Theorems.hex_86.hex_b4.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_RepVV_neg
import Theorems.hex_58.hex_2e.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_inMultiple_smul
import Theorems.hex_b6.hex_ff.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_lA_pow_mem
import Theorems.hex_b9.hex_02.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_map_smulA
import Theorems.hex_33.hex_91.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_exists_phiBridge
import Theorems.hex_7c.hex_91.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_inImg_of_Nimg
import Theorems.hex_a7.hex_d1.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_l_eq_unit_mul_pow
import Theorems.hex_50.hex_43.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_lemG_units
import Theorems.hex_e6.hex_b0.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_repVV_zero_coord
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b2.hex_e6.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_map_smulA
import Theorems.hex_96.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_p_ne_zero
import Theorems.hex_76.hex_72.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_smul
import Theorems.hex_61.hex_33.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_pow
import Theorems.hex_1a.hex_55.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_unit
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_84.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_pow
import Theorems.hex_a9.hex_ed.Thm_Formalism_MainNotions_WachCoordinates_Br_map_smulA
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_5b.hex_6c.Thm_P2M_Formalism_MainNotions_ArcLiftingSetup__D_smulA_308cfdd6df7d
import Theorems.hex_85.hex_2b.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__D_smulA_d71d56fe7302
import Theorems.hex_26.hex_52.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiBridge__A_cst_8cfc0ff11277
import Theorems.hex_1d.hex_a0.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiBridge____eq_7a1445b119bd
import Theorems.hex_8c.hex_e4.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_memN__00e0e1d328ea
import Theorems.hex_e5.hex_0f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcC_crisMap__VB_pow_beb0fd5d5020
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
import Theorems.hex_ba.hex_b3.Thm_P2M_Formalism_MainNotions_WachCoordinates__D_smulA_f04494b12ada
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]
open scoped TensorProduct
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution [NeZero n] [Fintype (K →ₐ[Qp] LL)] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (W : LocWach PD LL O v n) (hcase : Formalism.MainNotions.LiftingTheory.CaseA W)
    {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) {b w S η m : ℕ} {up : ZMod n → Bool}
    {size Mi hi : ZMod n → ℕ} (hB : HypB PD W T₁ T₂ F b w S η m up size Mi hi)
    (CR : ℝ) (hWR : Formalism.MainNotions.LiftingTheory.coreWR W CR)
    (hW₁ : Win W (arcOf b w S η up size) T₁) (hW₂ : Win W (arcOf b w S η up size) T₂)
    (hArc : ArcCore W) (hR2 : R2)
    (hO : ∀ x : O, 0 ≤ v (algebraMap O LL x)) (hOv : ∀ x : LL, 0 ≤ v x → ∃ y : O, algebraMap O LL y = x)
    (hinj : Function.Injective (algebraMap O LL)) (hP9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hSec : ArcSecMapCore W) (hHF : HorFrameCore W) (hFL : ArcFilLowCore W)
    (c : ZMod n) (hc : c ∈ (arcOf b w S η up size).cuts) {d : ℕ} (bb : Fin d → W.DD T₂)
    (sol : Fin d → ℕ → Fin d → LL)
    (hbb : IsHor W T₂ (c - (((arcOf b w S η up size).len c : ℕ) : ZMod n)) bb sol) (k₀ : Fin d)
    (hk₀ : InLpp W (arcOf b w S η up size) T₂ c bb k₀) (halt : Alt b η up size)
    (hlen : (arcOf b w S η up size).len c = 3) (hU : up (c - 2) = true)
    (hOK : (arcOf b w S η up size).OK)
    (hth : Formalism.MainNotions.LiftingTheory.AI W F (c - 2) + η + 2 * (arcOf b w S η up size).σ PD.p + 2 ≤ size (c - 2)) :
    ∃ (d₁ : ℕ) (b₁ : Fin d₁ → W.DD T₁) (sol₁ : Fin d₁ → ℕ → Fin d₁ → LL) (c₁ : Fin d₁ → O),
      IsHor W T₁ (c - (((arcOf b w S η up size).len c : ℕ) : ZMod n)) b₁ sol₁ ∧
      dvO W T₁ ((arcOf b w S η up size).len c) b₁ c₁ ∈ FilS W T₁ c 2 (size (c - 2)) ∧
      Formalism.MainNotions.TruncatedSeriesCountingBounds.crisMap B F.f (dvO W T₁ ((arcOf b w S η up size).len c) b₁ c₁) =
        ((PD.p : LL) ^ (2 * (arcOf b w S η up size).σ PD.p + 1)) •
          dv W T₂ ((arcOf b w S η up size).len c) bb (Pi.single k₀ 1) := by
  classical
  haveI : Fact PD.p.Prime := ⟨PD.hp⟩
  have hp11 : 11 ≤ PD.p := hB.1
  have hl5 : 5 ≤ PD.p := by omega
  have hSet := hB.2.1
  have hsur : Formalism.MainNotions.LiftingTheory.Sur W F := hSet.2.1
  have hJL : Formalism.MainNotions.LiftingTheory.JumpsLet W T₁ Mi hi := hSet.2.2.2.2.2.2
  have hnt : ∀ i, ¬ Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size i → size i ≤ w := hSet.2.2.2.2.2.1
  obtain ⟨Br⟩ := exists_phiBridge W hcase hP9 T₁ hW₁.1 hO hinj
  have hR := GS.ringData_of_caseA_of_p9 W hcase hP9
  have hqu : IsUnit (algebraMap (LetA O n) W.EE (qA W)) := GS.isUnit_qA hR
  have hqmem : qA W ∈ W.AΔ := GS.qA_mem W
  have hπmem : W.π₀ ∈ W.AΔ := GS.π₀_mem W
  have h1len : 1 ≤ (arcOf b w S η up size).len c := by rw [hlen]; norm_num

  have hac : c - (((arcOf b w S η up size).len c : ℕ) : ZMod n) + ((1 : ℕ) : ZMod n) = c - 2 := by
    rw [hlen]; push_cast; ring
  have hty2 : (arcOf b w S η up size).ty (c - ((2 : ℕ) : ZMod n)) = .up (size (c - 2)) := by
    simp [arcOf, hU]
  have htya : (arcOf b w S η up size).ty
      (c - (((arcOf b w S η up size).len c : ℕ) : ZMod n) + ((1 : ℕ) : ZMod n) - ((0 : ℕ) : ZMod n)) =
        .up (size (c - 2)) := by
    rw [hac]; simp [arcOf, hU]
  have hnt2 : ¬ Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size (c - 2) := by
    have h3 : sInf {d : ℕ | 1 ≤ d ∧ ¬ Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size (c - (d : ZMod n) + 1)} = 3 := hlen
    have hne : Set.Nonempty {d : ℕ | 1 ≤ d ∧ ¬ Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size (c - (d : ZMod n) + 1)} := by
      rcases Set.eq_empty_or_nonempty {d : ℕ | 1 ≤ d ∧ ¬ Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size (c - (d : ZMod n) + 1)} with h | h
      · rw [h, Nat.sInf_empty] at h3; exact absurd h3 (by norm_num)
      · exact h
    have hm := Nat.sInf_mem hne
    rw [h3] at hm
    have hm' : 1 ≤ 3 ∧ ¬ Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size (c - ((3 : ℕ) : ZMod n) + 1) := hm
    have e : c - ((3 : ℕ) : ZMod n) + 1 = c - 2 := by push_cast; ring
    rw [e] at hm'
    exact hm'.2
  have hwaG : size (c - 2) ≤ w + S := by have := hnt (c - 2) hnt2; omega
  have hΛ : abelian₂ W (arcOf b w S η up size) (c - (((arcOf b w S η up size).len c : ℕ) : ZMod n) + ((1 : ℕ) : ZMod n)) 1 =
      qA W ^ (w + S) := by
    simp [abelian₂, ArcP.Hs, ps, arcOf]

  obtain ⟨hJJ, hAT⟩ := hArc hcase hl5 _ hOK c hc 1 (le_refl _) h1len
  obtain ⟨-, C2₁, -, hD₁⟩ := hAT T₁ hW₁
  obtain ⟨-, -, -, hD₂⟩ := hAT T₂ hW₂
  obtain ⟨d₁, b₁, sol₁, hb₁⟩ := hHF hcase hl5 _ hOK T₁ hW₁ (c - (((arcOf b w S η up size).len c : ℕ) : ZMod n))
  obtain ⟨-, -, -, D4₁, -, -, -⟩ := hD₁ d₁ b₁ sol₁ hb₁
  obtain ⟨-, -, -, -, D5₂, -, -⟩ := hD₂ d bb sol hbb
  obtain ⟨-, μ, hμcris, hμrep⟩ := hSec hcase hl5 _ hOK c hc 1 (le_refl _) h1len T₁ T₂ F hW₁ hW₂ d₁ b₁ sol₁ hb₁ d bb sol hbb
  rw [hΛ] at C2₁ D4₁ D5₂ hμrep
  rw [hac] at C2₁ D4₁ D5₂ hμrep

  have hk2 := hk₀ 2 (by rw [hlen]; norm_num) (size (c - 2)) hty2
  rw [show (arcOf b w S η up size).len c = 1 + 2 from hlen, ArcLengthFourSecond.dv_shift] at hk2
  have hdesc := ArcLengthFourSecond.filS_unshift W T₂ c 2 hk2
  rw [show c - ((2 : ℕ) : ZMod n) = c - 2 by push_cast; rfl] at hdesc
  set G₀ := w + S with hG₀
  set wa := size (c - 2) with hwa
  set σ := (arcOf b w S η up size).σ PD.p with hσ
  set AI := Formalism.MainNotions.LiftingTheory.AI W F (c - 2) with hAI
  set c' := c - (((arcOf b w S η up size).len c : ℕ) : ZMod n) with hc'
  set M := (arcOf b w S η up size).M PD.p with hM

  set qi : W.EE := ((hqu.unit⁻¹ : W.EEˣ) : W.EE) with hqi
  have hqq : algebraMap (LetA O n) W.EE (qA W) * qi = 1 := IsUnit.mul_val_inv hqu
  set g₂ : W.EE := qi ^ wa * algebraMap (LetA O n) W.EE (letE (c - 2)) with hg₂
  have hpow : algebraMap (LetA O n) W.EE (qA W) ^ G₀ * qi ^ wa =
      algebraMap (LetA O n) W.EE (qA W) ^ (G₀ - wa) := by
    conv_lhs => rw [show G₀ = (G₀ - wa) + wa by omega, pow_add, mul_assoc, ← mul_pow, hqq, one_pow, mul_one]
  have hg₂Λ : algebraMap (LetA O n) W.EE (qA W ^ G₀) * g₂ =
      algebraMap (LetA O n) W.EE (letE (c - 2) * 1 * qA W ^ (G₀ - wa)) := by
    rw [hg₂, map_pow, ← mul_assoc, hpow, map_mul, map_mul, map_one, map_pow]; ring
  have hg₂q : algebraMap (LetA O n) W.EE (qA W ^ wa) * g₂ =
      algebraMap (LetA O n) W.EE (letE (c - 2) * qA W ^ 0 * 1) := by
    rw [hg₂, map_pow, ← mul_assoc, ← mul_pow, hqq, one_pow, one_mul, pow_zero, mul_one, mul_one]
  set f₂ : Fin d → W.EE := fun k => if k = k₀ then g₂ else 0 with hf₂
  have hf₂fr : ∀ k, InFr W (c - 2) 1 (qA W ^ G₀) (f₂ k) := by
    intro k
    by_cases hk : k = k₀
    · simp only [hf₂, if_pos hk]; exact ⟨_, W.AΔ.pow_mem hqmem _, hg₂Λ⟩
    · simp only [hf₂, if_neg hk]; exact ⟨0, W.AΔ.zero_mem, by simp⟩
  have hf₂NL : InNL W T₂ (c - 2) 1 (qA W ^ G₀) bb f₂ := by
    refine ⟨hf₂fr, 0, 1, fun _ => g₂, fun _ => Pi.single k₀ 1, fun _ _ => -(wa : ℤ), fun _ => ⟨?_, ?_⟩, ?_⟩
    · show InFr W (c - 2) (∏ s ∈ Finset.range 1, ps W s ^ (-(wa : ℤ)).toNat)
        (∏ s ∈ Finset.range 1, ps W s ^ (-(-(wa : ℤ))).toNat) g₂
      simp only [Finset.prod_range_one, neg_neg, Int.toNat_natCast]
      rw [Int.toNat_of_nonpos (by omega), show ps W 0 = qA W by simp [ps]]
      exact ⟨1, W.AΔ.one_mem, hg₂q⟩
    · intro s hs
      interval_cases s
      rw [neg_neg, ArcLengthFourSecond.dvO_single]
      exact hdesc
    · intro k
      simp only [Fin.sum_univ_one]
      by_cases hk : k = k₀
      · subst hk; simp [hf₂, lE]
      · simp [hf₂, hk, lE, Pi.single_apply]
  obtain ⟨x₂, hx₂N, hx₂R⟩ := D5₂ f₂ hf₂NL

  have hK : Formalism.MainNotions.LiftingTheory.KillsΔ W F (c - 2) (W.π₀ ^ AI) := (hWR hcase T₁ T₂ F Mi hi hsur hJL (c - 2)).2.1
  obtain ⟨y, hyN, hyl, rfl⟩ := hx₂N
  have hyN' := (lemGB_memNΔ W).1 hyN
  have hyNl : y ∈ W.Nl T₂ (c - 2) := Submodule.mem_map.2 ⟨y, hyN'.1, by simpa using hyl⟩
  have hΔ := (lemG_units W hcase hP9 hW₁.1 hO hOv hinj).2.2
  have hπA : W.π₀ ^ AI ∈ W.AΔ := W.AΔ.pow_mem hπmem _
  have hzΔ : ∀ δ ∈ W.DelF, W.γD T₂ δ (W.π₀ ^ AI • y) = W.π₀ ^ AI • y := fun δ hδ => by
    rw [GS.γD_smulA W T₂ δ, hπA δ hδ, hyN'.2 δ hδ]
  obtain ⟨n₁, hn₁, hFn₁⟩ := inImg_of_Nimg W hΔ F (c - 2) (hK y hyNl hyN'.2) hzΔ
  have hidem : (letE (c - 2) : LetA O n) * letE (c - 2) = letE (c - 2) := by
    unfold letE; rw [← Pi.single_mul, one_mul]
  have hn₁F : InFNc W T₁ (c - 2) 1 n₁ := by
    obtain ⟨hN, hNl⟩ := (lemGB_inNΔi_iff W).1 hn₁
    obtain ⟨z, -, hz⟩ := Submodule.mem_map.1 hNl
    refine ⟨n₁, hN, ?_, (one_smul _ _).symm⟩
    rw [← hz]
    simp [smul_smul, hidem]
  obtain ⟨g₁, hg₁NL, hg₁R⟩ := D4₁ n₁ hn₁F

  have hP₁ : InFP W T₁ c' 1 1 (qA W ^ G₀ • (lA W ^ σ • n₁)) := by
    rw [smul_comm]; exact TypesA.inMultiple_smul W (TypesA.lA_pow_mem W σ) (C2₁ n₁ hn₁F)
  have hRa := hμrep (lA W ^ σ • n₁) g₁ hP₁ hg₁NL.1 hg₁R
  have hmemσA : lA W ^ σ * W.π₀ ^ AI ∈ W.AΔ := W.AΔ.mul_mem (TypesA.lA_pow_mem W σ) hπA
  have hRb : RepVV W T₂ c' 1 M (qA W ^ G₀) bb sol (W.map F (lA W ^ σ • n₁))
      (fun k => algebraMap (LetA O n) W.EE (lA W ^ σ * W.π₀ ^ AI) * (lE W σ * f₂ k)) := by
    have e : W.map F (lA W ^ σ • n₁) = (lA W ^ σ * W.π₀ ^ AI) • ((1 : LetA O n) • y) := by
      rw [TypesA.map_smulA, hFn₁, one_smul, smul_smul]
    rw [e]; exact ArcLengthFourSecond.repVV_smulA W _ hmemσA hx₂R
  have hR0 := TypesA.RepVV_add W hRa (TypesA.RepVV_neg W hRb)
  rw [add_neg_cancel] at hR0
  have hMpos : 1 ≤ M := by rw [hM]; unfold ArcP.M; exact Nat.le_add_left 1 _
  have hφπ : W.φA W.π₀ = Br.cst Br.P.u * W.π₀ * qA W ^ (PD.p - 1) := by
    rw [Br.π₀_eq, Br.φA_cst, Br.P.hφ0, Br.cst_mul, Br.cst_mul, Br.cst_pow, ← Br.π₀_eq, ← Br.qA_eq]
  have hN : ∃ N : ℕ, ∃ w' ∈ W.AΔ, ((W.φA ^ 1) W.π₀) ^ N = W.π₀ * (qA W ^ G₀) ^ 2 * w' := by
    have h1 : 2 * G₀ + 1 ≤ (PD.p - 1) * (2 * G₀ + 1) := Nat.le_mul_of_pos_left _ (by omega)
    obtain ⟨r, hr⟩ : ∃ r, (PD.p - 1) * (2 * G₀ + 1) = 2 * G₀ + r :=
      ⟨_, (Nat.add_sub_cancel' (le_trans (Nat.le_succ _) h1)).symm⟩
    refine ⟨2 * G₀ + 1, Br.cst Br.P.u ^ (2 * G₀ + 1) * W.π₀ ^ (2 * G₀) * qA W ^ r,
      W.AΔ.mul_mem (W.AΔ.mul_mem (W.AΔ.pow_mem (Br.cst_mem _) _) (W.AΔ.pow_mem hπmem _)) (W.AΔ.pow_mem hqmem _), ?_⟩
    rw [pow_one, hφπ, mul_pow, mul_pow, ← pow_mul, hr]
    ring
  obtain ⟨Kc, hKc⟩ := repVV_zero_coord W hcase hP9 hinj T₂ hW₂.1 c' 1 M hMpos (qA W ^ G₀)
    (W.AΔ.pow_mem hqmem _) (by rw [map_pow]; exact hqu.pow _) hN bb sol hbb _ hR0
  rw [hac] at hKc

  set E : LetA O n := letE (c - 2) with hE
  have hEE : algebraMap (LetA O n) W.EE E * algebraMap (LetA O n) W.EE E = algebraMap (LetA O n) W.EE E := by
    rw [← map_mul, hidem]
  choose u₁ hu₁ hu₁eq using fun m => hg₁NL.1 m
  choose G₁ hG₁ using fun m => ArcLengthFourSecond.letter_rep Br (c - 2) (u₁ m) (hu₁ m)
  choose u₂ hu₂ hu₂eq using hKc
  choose G₂ hG₂ using fun k => ArcLengthFourSecond.letter_rep Br (c - 2) (u₂ k) (hu₂ k)
  set Φ : PowerSeries O := (PowerSeries.X - PowerSeries.C ((PD.p : ℕ) : O)) ^ AI * PowerSeries.X ^ (G₀ - wa) with hΦ
  have hΦc : Br.cst Φ = W.π₀ ^ AI * qA W ^ (G₀ - wa) := by
    rw [hΦ, Br.cst_mul, Br.cst_pow, Br.cst_pow, ← Br.π₀_eq, ← Br.qA_eq]

  have hPk : ∀ k, PowerSeries.C ((PD.p : ℕ) : O) ^ Kc *
      (∑ m, G₁ m * PowerSeries.C (μ m k) - if k = k₀ then PowerSeries.C ((PD.p : ℕ) : O) ^ (2 * σ) * Φ else 0) =
      PowerSeries.X ^ (2 * G₀) * ((PowerSeries.X - PowerSeries.C ((PD.p : ℕ) : O)) * G₂ k) := by
    intro k
    apply ArcLengthFourSecond.cst_letter_inj Br (c - 2)
    apply W.EE_inj
    have hm : ∀ m, algebraMap (LetA O n) W.EE (qA W ^ G₀) * (algebraMap (LetA O n) W.EE E * (g₁ m * algebraMap O W.EE (μ m k))) =
        algebraMap (LetA O n) W.EE (E * Br.cst (G₁ m) * algebraMap O (LetA O n) (μ m k)) := by
      intro m
      rw [show algebraMap (LetA O n) W.EE (qA W ^ G₀) * (algebraMap (LetA O n) W.EE E * (g₁ m * algebraMap O W.EE (μ m k))) =
          algebraMap (LetA O n) W.EE E * (algebraMap (LetA O n) W.EE (qA W ^ G₀) * g₁ m) * algebraMap O W.EE (μ m k) by ring,
        hu₁eq m, mul_one, hG₁ m, IsScalarTower.algebraMap_apply O (LetA O n) W.EE (μ m k), ← map_mul, ← map_mul, ← mul_assoc,
        hidem]
    have h2 : algebraMap (LetA O n) W.EE (qA W ^ G₀) * f₂ k =
        if k = k₀ then algebraMap (LetA O n) W.EE (E * 1 * qA W ^ (G₀ - wa)) else 0 := by
      by_cases hk : k = k₀
      · simp only [hf₂, if_pos hk]; exact hg₂Λ
      · simp [hf₂, hk]
    have h3 := hu₂eq k
    rw [show E * (W.π₀ * qA W ^ G₀) * u₂ k = (E * u₂ k) * (W.π₀ * qA W ^ G₀) by ring, hG₂ k] at h3
    have hsum : algebraMap (LetA O n) W.EE (qA W) ^ G₀ *
        (algebraMap (LetA O n) W.EE E * ∑ m, g₁ m * algebraMap O W.EE (μ m k)) =
        algebraMap (LetA O n) W.EE E * ∑ m, algebraMap (LetA O n) W.EE (Br.cst (G₁ m)) *
          algebraMap (LetA O n) W.EE (algebraMap O (LetA O n) (μ m k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have := hm m
      rw [map_pow] at this
      rw [this, map_mul, map_mul]
      ring
    have hq : algebraMap (LetA O n) W.EE (qA W) = algebraMap (LetA O n) W.EE W.π₀ + ((PD.p : ℕ) : W.EE) := by
      simp only [qA, lA, map_add, map_natCast]
    simp only [Br.cst_mul, Br.cst_pow, ArcLengthFourSecond.cst_sub, ArcLengthFourSecond.cst_sum, apply_ite Br.cst, ArcLengthFourSecond.cst_zero]
    rw [← Br.lA_eq, ← Br.qA_eq, hΦc]
    simp only [Br.cst_C]
    by_cases hk : k = k₀
    · rw [if_pos hk] at h2 ⊢
      simp only [map_mul, map_sub, map_sum, map_pow, map_natCast, map_one, map_neg, lA, lE, mul_one] at h3 h2 ⊢
      linear_combination (algebraMap (LetA O n) W.EE (qA W)) ^ G₀ * h3 - ((PD.p : ℕ) : W.EE) ^ Kc * hsum +
        (algebraMap (LetA O n) W.EE E * ((PD.p : ℕ) : W.EE) ^ Kc * ((PD.p : ℕ) : W.EE) ^ σ *
          (algebraMap (LetA O n) W.EE W.π₀) ^ AI * ((PD.p : ℕ) : W.EE) ^ σ) * h2 +
        (((PD.p : ℕ) : W.EE) ^ Kc * ((PD.p : ℕ) : W.EE) ^ (2 * σ) * (algebraMap (LetA O n) W.EE W.π₀) ^ AI *
          (algebraMap (LetA O n) W.EE (qA W)) ^ (G₀ - wa)) * hEE -
        (algebraMap (LetA O n) W.EE E * algebraMap (LetA O n) W.EE (Br.cst (G₂ k)) *
          (algebraMap (LetA O n) W.EE (qA W)) ^ (2 * G₀)) * hq
    · rw [if_neg hk] at h2 ⊢
      simp only [map_mul, map_sub, map_sum, map_pow, map_natCast, map_one, map_neg, map_zero, lA, lE, mul_one,
        sub_zero] at h3 h2 ⊢
      linear_combination (algebraMap (LetA O n) W.EE (qA W)) ^ G₀ * h3 - ((PD.p : ℕ) : W.EE) ^ Kc * hsum +
        (algebraMap (LetA O n) W.EE E * ((PD.p : ℕ) : W.EE) ^ Kc * ((PD.p : ℕ) : W.EE) ^ σ *
          (algebraMap (LetA O n) W.EE W.π₀) ^ AI * ((PD.p : ℕ) : W.EE) ^ σ) * h2 -
        (algebraMap (LetA O n) W.EE E * algebraMap (LetA O n) W.EE (Br.cst (G₂ k)) *
          (algebraMap (LetA O n) W.EE (qA W)) ^ (2 * G₀)) * hq
  have hp0 : ((PD.p : ℕ) : O) ≠ 0 := GS.p_ne_zero W

  have hcoef : ∀ j < 2 * G₀, ∀ k, ∑ m, PowerSeries.coeff j (G₁ m) * μ m k =
      if k = k₀ then ((PD.p : ℕ) : O) ^ (2 * σ) * PowerSeries.coeff j Φ else 0 := by
    intro j hj k
    have h := congrArg (PowerSeries.coeff j) (hPk k)
    rw [show (PowerSeries.C ((PD.p : ℕ) : O)) ^ Kc = PowerSeries.C (((PD.p : ℕ) : O) ^ Kc) from (map_pow _ _ _).symm,
      show (PowerSeries.C ((PD.p : ℕ) : O)) ^ (2 * σ) = PowerSeries.C (((PD.p : ℕ) : O) ^ (2 * σ)) from
        (map_pow _ _ _).symm] at h
    simp only [PowerSeries.coeff_X_pow_mul', if_neg (show ¬ 2 * G₀ ≤ j by omega), PowerSeries.coeff_C_mul, map_sub,
      map_sum, PowerSeries.coeff_mul_C, apply_ite (PowerSeries.coeff j), map_zero] at h
    rcases mul_eq_zero.1 h with h0 | h0
    · exact absurd h0 (pow_ne_zero _ hp0)
    · exact sub_eq_zero.1 h0

  have hgap : ∀ c₀ : Fin d₁ → O, dvO W T₁ 1 b₁ c₀ ∈ FilS W T₁ (c - 2) 0 ((η : ℤ) + 1) →
      dvO W T₁ 1 b₁ c₀ ∈ FilS W T₁ (c - 2) 0 (wa : ℤ) := by
    intro c₀ h
    have := (hFL hcase hl5 _ hOK c hc 1 (le_refl _) h1len T₁ hW₁ d₁ b₁ sol₁ hb₁ c₀ 0 (by norm_num)).2 wa htya
    rw [hac] at this
    exact this h
  have hdvO_smul : ∀ (r : O) (x : Fin d₁ → O), dvO W T₁ 1 b₁ (fun m => r * x m) = algebraMap O LL r • dvO W T₁ 1 b₁ x := by
    intro r x
    rw [ArcLengthFourSecond.dvO_eq_sum, ArcLengthFourSecond.dvO_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, mul_smul]
  obtain ⟨κ, I, gg, c₀, α, hI, hsumI⟩ := hg₁NL.2
  have hId : ∀ i, ∃ v ∈ W.AΔ, algebraMap (LetA O n) W.EE (qA W ^ (-(α i 0)).toNat) * gg i =
      algebraMap (LetA O n) W.EE (E * qA W ^ (α i 0).toNat * v) := by
    intro i
    have := (hI i).1
    simp only [InId, Finset.prod_range_one] at this
    rw [show ps W 0 = qA W by simp [ps]] at this
    exact this
  choose v hv hveq using hId
  choose V hV using fun i => ArcLengthFourSecond.letter_rep Br (c - 2) (v i) (hv i)
  set N' : ℕ := G₀ + ∑ i, (-(α i 0)).toNat with hN'
  have hnle : ∀ i, (-(α i 0)).toNat ≤ ∑ i, (-(α i 0)).toNat := fun i =>
    Finset.single_le_sum (f := fun i => (-(α i 0)).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hX : ∀ m, PowerSeries.X ^ (N' - G₀) * (PowerSeries.C (((PD.p : ℕ) : O) ^ κ) * G₁ m) =
      ∑ i, PowerSeries.X ^ (N' - (-(α i 0)).toNat + (α i 0).toNat) * (V i * PowerSeries.C (c₀ i m)) := by
    intro m
    apply ArcLengthFourSecond.cst_letter_inj Br (c - 2)
    apply W.EE_inj
    have hL : algebraMap (LetA O n) W.EE (qA W) ^ N' * (lE W κ * g₁ m) =
        algebraMap (LetA O n) W.EE (E * Br.cst (PowerSeries.X ^ (N' - G₀) *
          (PowerSeries.C (((PD.p : ℕ) : O) ^ κ) * G₁ m))) := by
      have e1 := hu₁eq m
      rw [mul_one, hG₁ m] at e1
      rw [Br.cst_mul, Br.cst_pow, Br.cst_mul, Br.cst_C, ← Br.qA_eq]
      have e2 : algebraMap (LetA O n) W.EE (qA W) ^ N' * (lE W κ * g₁ m) =
          algebraMap (LetA O n) W.EE (qA W) ^ (N' - G₀) * lE W κ * (algebraMap (LetA O n) W.EE (qA W ^ G₀) * g₁ m) := by
        have hNG : N' - G₀ + G₀ = N' := Nat.sub_add_cancel (by omega)
        rw [map_pow]
        conv_lhs => rw [← hNG, pow_add]
        ring
      rw [e2, e1]
      simp only [map_mul, map_pow, lE, map_natCast]
      ring
    have hR : ∀ i, algebraMap (LetA O n) W.EE (qA W) ^ N' * (gg i * algebraMap O W.EE (c₀ i m)) =
        algebraMap (LetA O n) W.EE (E * Br.cst (PowerSeries.X ^ (N' - (-(α i 0)).toNat + (α i 0).toNat) *
          (V i * PowerSeries.C (c₀ i m)))) := by
      intro i
      have e1 := hveq i
      rw [show E * qA W ^ (α i 0).toNat * v i = qA W ^ (α i 0).toNat * (E * v i) by ring, hV i] at e1
      rw [Br.cst_mul, Br.cst_pow, Br.cst_mul, Br.cst_C, ← Br.qA_eq]
      have e2 : algebraMap (LetA O n) W.EE (qA W) ^ N' * (gg i * algebraMap O W.EE (c₀ i m)) =
          algebraMap (LetA O n) W.EE (qA W) ^ (N' - (-(α i 0)).toNat) *
            (algebraMap (LetA O n) W.EE (qA W ^ (-(α i 0)).toNat) * gg i) * algebraMap O W.EE (c₀ i m) := by
        have hNG : N' - (-(α i 0)).toNat + (-(α i 0)).toNat = N' := Nat.sub_add_cancel (by have := hnle i; omega)
        rw [map_pow]
        conv_lhs => rw [← hNG, pow_add]
        ring
      rw [e2, e1, IsScalarTower.algebraMap_apply O (LetA O n) W.EE (c₀ i m)]
      simp only [map_mul, map_pow, pow_add]
      ring
    have hs := hsumI m
    beta_reduce at hs
    rw [← hL, hs, Finset.mul_sum, ArcLengthFourSecond.cst_sum, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => hR i
  have hFil : ∀ j < G₀ - η, dvO W T₁ 1 b₁ (fun m => PowerSeries.coeff j (G₁ m)) ∈ FilS W T₁ (c - 2) 0 (wa : ℤ) := by
    intro j hj
    set r : Fin I → O := fun i => if N' - (-(α i 0)).toNat + (α i 0).toNat ≤ N' - G₀ + j then
      PowerSeries.coeff (N' - G₀ + j - (N' - (-(α i 0)).toNat + (α i 0).toNat)) (V i) else 0 with hr
    have hvec : ∀ m, ((PD.p : ℕ) : O) ^ κ * PowerSeries.coeff j (G₁ m) = ∑ i, r i * c₀ i m := by
      intro m
      have h := congrArg (PowerSeries.coeff (N' - G₀ + j)) (hX m)
      rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left, PowerSeries.coeff_C_mul, map_sum] at h
      rw [h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PowerSeries.coeff_X_pow_mul']
      simp only [hr]
      split_ifs
      · rw [PowerSeries.coeff_mul_C]
      · rw [zero_mul]
    have hsumFil : dvO W T₁ 1 b₁ (fun m => ((PD.p : ℕ) : O) ^ κ * PowerSeries.coeff j (G₁ m)) ∈
        FilS W T₁ (c - 2) 0 (wa : ℤ) := by
      have e : dvO W T₁ 1 b₁ (fun m => ((PD.p : ℕ) : O) ^ κ * PowerSeries.coeff j (G₁ m)) =
          ∑ i, algebraMap O LL (r i) • dvO W T₁ 1 b₁ (c₀ i) := by
        simp_rw [hvec, ArcLengthFourSecond.dvO_eq_sum, Finset.smul_sum, map_sum, Finset.sum_smul, map_mul, mul_smul]
        exact Finset.sum_comm
      rw [e]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : N' - (-(α i 0)).toNat + (α i 0).toNat ≤ N' - G₀ + j
      · refine Submodule.smul_mem _ _ (hgap _ ?_)
        have hc := (hI i).2 0 (by norm_num)
        refine ArcLengthFourSecond.filS_mono W T₁ (c - 2) 0 ?_ hc
        have := hnle i
        omega
      · simp only [hr, if_neg hi, map_zero, zero_smul]
        exact Submodule.zero_mem _
    rw [hdvO_smul] at hsumFil
    have hne : algebraMap O LL (((PD.p : ℕ) : O) ^ κ) ≠ 0 := by
      rw [map_pow, map_natCast]; exact pow_ne_zero _ (Formalism.MainNotions.UnusedSlot80.ArcF.p_ne_zero W)
    exact (Submodule.smul_mem_iff _ hne).1 hsumFil

  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨uu, huu⟩ := l_eq_unit_mul_pow (l := PD.p) hϖ hp0
  have heO : 1 ≤ eO (O := O) PD.p := by
    by_contra h0
    have h00 : eO (O := O) PD.p = 0 := by omega
    rw [h00, pow_zero, mul_one] at huu
    exact ((IsLocalRing.mem_maximalIdeal _).1 Br.P.hl) (huu ▸ uu.isUnit)
  have hnot : ¬ (PowerSeries.C (((PD.p : ℕ) : O) ^ (2 * σ)) * 1 *
      (PowerSeries.X - PowerSeries.C ((PD.p : ℕ) : O)) ^ AI * PowerSeries.X ^ (G₀ - wa) ∈
        Ideal.span {PowerSeries.C (ϖ ^ (eO (O := O) PD.p * (2 * σ + 1))), (PowerSeries.X : PowerSeries O) ^ (G₀ - η)}) := by
    intro hmem
    have h1 : ϖ ^ (eO (O := O) PD.p * 0) ∣ PowerSeries.constantCoeff (1 : PowerSeries O) := by simp
    have h2 : ¬ ϖ ^ (eO (O := O) PD.p * 0 + 1) ∣ PowerSeries.constantCoeff (1 : PowerSeries O) := by
      rw [mul_zero, zero_add, pow_one, map_one, ← isUnit_iff_dvd_one]; exact hϖ.not_isUnit
    have := hR2 O ϖ hϖ PD.p PD.hp _ uu heO huu 1 (2 * σ) AI (G₀ - wa) (G₀ - η) 0 _ h1 h2 (by omega) hmem
    have heO' : ((eO (O := O) PD.p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show eO (O := O) PD.p ≠ 0 by omega)
    rw [Nat.cast_mul, mul_div_cancel_left₀ _ heO'] at this
    push_cast at this
    linarith
  obtain ⟨j, hj, hjnd⟩ : ∃ j < G₀ - η, ¬ ϖ ^ (eO (O := O) PD.p * (2 * σ + 1)) ∣
      PowerSeries.coeff j (PowerSeries.C (((PD.p : ℕ) : O) ^ (2 * σ)) * 1 *
        (PowerSeries.X - PowerSeries.C ((PD.p : ℕ) : O)) ^ AI * PowerSeries.X ^ (G₀ - wa)) := by
    by_contra hall
    push_neg at hall
    exact hnot (ArcLengthFourSecond.mem_span_of_coeff _ _ _ hall)
  rw [mul_one, mul_assoc, ← hΦ, PowerSeries.coeff_C_mul] at hjnd
  set t := PowerSeries.coeff j Φ with ht

  have hpt : ¬ ((PD.p : ℕ) : O) ∣ t := by
    intro hd
    apply hjnd
    obtain ⟨t', ht'⟩ := hd
    refine ⟨(uu : O) ^ (2 * σ + 1) * t', ?_⟩
    rw [ht', ← mul_assoc, ← pow_succ, huu, mul_pow, ← pow_mul]
    ring
  obtain ⟨rq, hrq⟩ : t ∣ ((PD.p : ℕ) : O) := by
    have ht0 : t ≠ 0 := fun h0 => hpt (h0 ▸ dvd_zero _)
    obtain ⟨r₀, ut, hut⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht0 hϖ
    by_cases hr : eO (O := O) PD.p ≤ r₀
    · have hpow : ϖ ^ r₀ = ϖ ^ eO (O := O) PD.p * ϖ ^ (r₀ - eO (O := O) PD.p) := by
        rw [← pow_add, Nat.add_sub_cancel' hr]
      have hu1 : (uu : O) * ((uu⁻¹ : Oˣ) : O) = 1 := uu.mul_inv
      exact absurd ⟨(ut : O) * ((uu⁻¹ : Oˣ) : O) * ϖ ^ (r₀ - eO (O := O) PD.p), by
        rw [hut, huu]
        linear_combination (ut : O) * hpow - ((ut : O) * ϖ ^ eO (O := O) PD.p * ϖ ^ (r₀ - eO (O := O) PD.p)) * hu1⟩ hpt
    · have hpow : ϖ ^ eO (O := O) PD.p = ϖ ^ r₀ * ϖ ^ (eO (O := O) PD.p - r₀) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hu2 : (ut : O) * ((ut⁻¹ : Oˣ) : O) = 1 := ut.mul_inv
      refine ⟨(uu : O) * ((ut⁻¹ : Oˣ) : O) * ϖ ^ (eO (O := O) PD.p - r₀), ?_⟩
      rw [hut, huu]
      linear_combination (uu : O) * hpow - ((uu : O) * ϖ ^ r₀ * ϖ ^ (eO (O := O) PD.p - r₀)) * hu2

  set c₁ : Fin d₁ → O := fun m => rq * PowerSeries.coeff j (G₁ m) with hc₁
  have hFil1 : dvO W T₁ 1 b₁ c₁ ∈ FilS W T₁ (c - 2) 0 (wa : ℤ) := by
    rw [hc₁, hdvO_smul]
    exact Submodule.smul_mem _ _ (hFil j (by omega))
  have hμc : ∀ k, ∑ m, c₁ m * μ m k = if k = k₀ then ((PD.p : ℕ) : O) ^ (2 * σ + 1) else 0 := by
    intro k
    simp only [hc₁, mul_assoc, ← Finset.mul_sum]
    rw [hcoef j (by omega) k]
    split_ifs
    · rw [← ht, pow_succ, hrq]; ring
    · rw [mul_zero]
  have hcris1 : Formalism.MainNotions.TruncatedSeriesCountingBounds.crisMap B F.f (dvO W T₁ 1 b₁ c₁) =
      ((PD.p : LL) ^ (2 * σ + 1)) • dv W T₂ 1 bb (Pi.single k₀ 1) := by
    rw [ArcLengthFourSecond.dvO_eq_sum, map_sum]
    simp_rw [map_smul, hμcris, ArcLengthFourSecond.dvO_eq_sum, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← map_mul, ← map_sum, hμc]
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨d₁, b₁, sol₁, c₁, hb₁, ?_, ?_⟩
  · rw [show (arcOf b w S η up size).len c = 1 + 2 from hlen, ArcLengthFourSecond.dvO_shift]
    exact ArcLengthFourSecond.filS_shift W T₁ 2 (by push_cast; rfl) hFil1
  · rw [show (arcOf b w S η up size).len c = 1 + 2 from hlen, ArcLengthFourSecond.dvO_shift, ArcLengthFourSecond.dv_shift,
      Formalism.MainNotions.UnusedSlot80.ArcC.crisMap_φVB_pow, hcris1, map_smul]
end Formalism.MainNotions.N.FrobeniusPowerSeries
