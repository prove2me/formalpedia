-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.zd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:58:13.251487+00:00
-- url     : https://prove2.me/submissions/21999275-9d4d-46de-a332-ee881ee2e5e1

import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Definitions.hex_7e.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsTruncIff
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerSmulOfLevelOne
import Theorems.hex_6c.hex_d8.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_partialSum_gamma_sub
import Theorems.hex_e9.hex_f0.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_idempotent_smul_partialSum
import Theorems.hex_af.hex_80.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_redT
import Theorems.hex_b3.hex_d2.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_Pp_tt
import Theorems.hex_f5.hex_3e.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_hc_of
import Theorems.hex_d3.hex_bd.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_keyF__c7ceaf5d8383
import Theorems.hex_20.hex_b5.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_partialSum_mem_uniformizer_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_89.hex_86.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L_osmul
import Theorems.hex_18.hex_aa.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L_sub
import Theorems.hex_2a.hex_8c.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_eY_mono
import Theorems.hex_dc.hex_3c.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_let_fix
import Theorems.hex_d2.hex_81.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_sat
import Theorems.hex_3e.hex_4d.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_P0
import Theorems.hex_00.hex_89.Thm_Formalism_MainNotions_LiftingTheory_frame_p9A
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_76.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_InFP_osmul
import Theorems.hex_05.hex_be.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_formal_unique
import Theorems.hex_8d.hex_2f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_add
import Theorems.hex_9a.hex_0f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_of_mem
import Theorems.hex_e9.hex_8f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_sub
import Theorems.hex_8a.hex_24.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_sum
import Theorems.hex_ef.hex_18.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lsmul_eq
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_84.hex_b1.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L___cc6cd99a99ed
import Theorems.hex_6b.hex_24.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_letter_36a932d20617
import Theorems.hex_88.hex_14.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_osmul_9c52eff98009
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
theorem _root_.solution [NeZero n] [IsDomain O] (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hH : Formalism.MainNotions.LiftingTheory.coreH W) (hR : Formalism.MainNotions.LiftingTheory.lifta_Ring W) (hsp : Formalism.MainNotions.ArcLiftingSetup.SATPcore W)
    (hA : Formalism.MainNotions.LiftingTheory.CaseA W)
    (h2 : ∀ j r : ℕ, ∃ u ∈ W.AΔ, ∃ u' ∈ W.AΔ, u * u' = 1 ∧
      ((W.φA ^ j) W.π₀) ^ r = u * W.π₀ ^ r * ∏ k ∈ Finset.range j, Formalism.MainNotions.LiftingTheory.pk W k ^ ((PD.p - 1) * r))
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (i : ZMod n) {j M X σ : ℕ} (hj : 1 ≤ j)
    (hXM : X ≤ (PD.p - 1) * M) {ζ t : W.DD T} (hD : Formalism.MainNotions.CrystallineLiftingInputs.DL W T i ζ)
    (hMζ : Formalism.MainNotions.CrystallineLiftingInputs.InPN W T M ζ) (ht : Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.IsTrZ W T i j M X σ ζ t) :
    Formalism.MainNotions.ArcLiftingSetup.InFP W T i j (Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X) t := by
  obtain ⟨c, r, s, hc, hrs, rfl⟩ := ht
  have hr9 := (Formalism.MainNotions.LiftingTheory.frame_p9A W h9 hA T hT).1
  have hcN := hc_of W hc
  set K0 := max M X + 1
  have hMK : M ≤ K0 := by omega
  obtain ⟨t1, a, ha, haΔ, hae⟩ := hc.2.2 M
  rw [← partialSum_gamma_sub] at hae
  obtain ⟨ζ0, hζ0, hζ0Δ, hζ⟩ := hMζ

  have hPl := idempotent_smul_partialSum W T i M (fun y => InNΔi_letter W T i (hcN y))
  have hγP : W.γ T (((PD.p : ℕ) : O) ^ t1 • P0 W T M c) - ((PD.p : ℕ) : O) ^ t1 • P0 W T M c =
      W.π₀ ^ M • (((PD.p : ℕ) : O) ^ (t1 + Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p M) • ζ0 - a) := by
    rw [(W.γ T).map_smul, ← smul_sub]
    rw [show ((PD.p : ℕ) : O) ^ t1 • (W.γ T (P0 W T M c) - P0 W T M c) =
        ((PD.p : ℕ) : O) ^ t1 • (((PD.p : ℕ) : O) ^ Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p M • ζ) - W.π₀ ^ M • a by
      rw [← hae]; simp only [smul_sub]; abel]
    rw [hζ, smul_smul, ← pow_add, smul_comm (((PD.p : ℕ) : O) ^ (t1 + Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p M)) (W.π₀ ^ M) ζ0,
      smul_sub]
  obtain ⟨hz, hzv⟩ := let_fix W T i M
    ((W.N T).sub_mem ((W.N T).smul_of_tower_mem _ hζ0) ha)
    (fun δ hδ => by rw [map_sub, map_smul, hζ0Δ δ hδ, haΔ δ hδ])
    (L_sub W (L_γ W (L_osmul W _ hPl)) (L_osmul W _ hPl)) hγP
  obtain ⟨E', hE', hPE⟩ := partialSum_mem_uniformizer_mul W hr9.1 T i M hc.1 hcN
  obtain ⟨k, x, hx, hkx⟩ := formal_unique W T i hinj hO2 hr9.1 hr9.2.2.1 (hH hA T hT i).1
    (hH hA T hT i).2.1 M _ ⟨((PD.p : ℕ) : O) ^ t1 • E', InNΔi_osmul W T i _ hE', by rw [hPE, smul_comm]⟩
    ⟨_, hz, hzv⟩

  obtain ⟨Gv, hGv, hred⟩ := redT W hR T i hcN hrs (t1 + k)
  have hS : ∑ y ∈ Finset.range K0, s y • ((W.φD T) ^ j) (c y) ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T i j :=
    Pp_tt W hR T i hcN hrs
  refine sat W hsp hA T hT i j M X hS (Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p K0 + (t1 + k)) ?_
  rw [hred]
  refine inMultiple_sub W T i j _ (InFP_osmul W T i j _ _ ?_) (inMultiple_of_mem W T i j _ hGv)

  have hsplit : ((PD.p : ℕ) : O) ^ (t1 + k) • P0 W T K0 c =
      ((PD.p : ℕ) : O) ^ (Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p K0 - Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p M) •
        (Formalism.MainNotions.ArcLiftingSetup.lA W ^ k • (((PD.p : ℕ) : O) ^ t1 • P0 W T M c)) +
      ∑ y ∈ Finset.Ico M K0, ((PD.p : ℕ) : O) ^ (t1 + k +
        (Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p K0 - Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y)) • (W.π₀ ^ y • c y) := by
    rw [P0, ← Finset.sum_range_add_sum_Ico _ hMK, smul_add, Finset.smul_sum, Finset.smul_sum, P0,
      Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun y hy => ?_
      have hyM := Finset.mem_range.1 hy
      have h1 := eY_mono (PD := PD) (le_of_lt hyM)
      have h2' := eY_mono (PD := PD) hMK
      have h3 := h1.trans h2'
      rw [← lsmul_eq]
      simp only [smul_smul, ← pow_add]
      congr 2
      zify [h1, h2', h3]
      ring
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [smul_smul, ← pow_add]
  rw [hsplit, hkx, map_add, map_sum]
  refine inMultiple_add W T i j _ (?_) (inMultiple_sum W T i j _ _ _ fun y hy => ?_)
  · rw [LinearMap.map_smul_of_tower]
    exact InFP_osmul W T i j _ _ (keyF' W hr9.1 h2 T i hj le_rfl hXM hx)
  · have hy := Finset.mem_Ico.1 hy
    rw [LinearMap.map_smul_of_tower]
    refine InFP_osmul W T i j _ _ (keyF' W hr9.1 h2 T i hj hy.1 ?_ (hcN y))
    exact le_trans hXM (Nat.mul_le_mul_left _ hy.1)
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
