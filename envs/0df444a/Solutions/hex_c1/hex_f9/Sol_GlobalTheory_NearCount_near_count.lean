-- Prove2me | solution 1 for GlobalTheory.NearCount.near_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:50:29.404719+00:00
-- url     : https://prove2.me/submissions/be721197-6993-400a-b231-60231f120628

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_89.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SubquotientSizeInequality
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Definitions.hex_05.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSizeEqLeast
import Definitions.hex_f9.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAndNcardLeProdOfLevels
import Definitions.hex_54.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PackingGeometricMeanSubspaces
import Definitions.hex_84.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRealSubmoduleBlockFinrankLe
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSubmoduleSkewBlockFinrankLe
import Definitions.hex_46.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarProjectionInfOrthogonalEqOfMemOrthogonal
import Definitions.hex_10.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFramesSubspace
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LoweringDifferenceOfIsometries
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdFirstBlocksByLayers
import Definitions.hex_08.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerAddInnerEqZeroSpan
import Definitions.hex_1d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PowLePowRatio
import Theorems.hex_39.hex_2c.Thm_GlobalTheory_NearCount_core_count
import Theorems.hex_a3.hex_9c.Thm_GlobalTheory_NearCount_mem_perpIn
import Theorems.hex_db.hex_6c.Thm_GlobalTheory_NearCount_exists_chain
import Theorems.hex_95.hex_b8.Thm_GlobalTheory_NearCount_mem_lowSet
import Theorems.hex_2b.hex_3d.Thm_GlobalTheory_NearCount_pow_le_pow_ratio
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_01.hex_af.Thm_GlobalTheory_CountSteps_steps
import Theorems.hex_7e.hex_8c.Thm_GlobalTheory_Count_PerpStep_main
import Theorems.hex_b6.hex_73.Thm_GlobalTheory_InnerSumZeroSpan_main
import Theorems.hex_d3.hex_89.Thm_GlobalTheory_prod_first_blocks_by_layers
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
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main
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
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open GlobalTheory.IndefiniteRowSideFullHecke.SubquotientSizeInequality
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.NearCount
variable (I : AutInst) (x : I.GA)
namespace GlobalTheory.NearCount
theorem _root_.solution : ∀ (I : AutInst) (x : I.GA) (de : ℝ), 0 < de → de < 1 / 4 → ∀ (a : ℕ) (j : Fin a → ℕ) (τ : Fin a → ℝ), HasType I x j τ → (nearSet I x de).Finite ∧ (((nearSet I x de).ncard : ℕ) : ℝ) ≤ layerProd I.n I.f j τ (fun la => 1 + 12 * de / la) := by
  intro I x de hde hde' a j τ hty
  classical
  obtain ⟨G, t, h0, hmono, hsat, hperp, hLe, hLt, ht, hti, hta⟩ := exists_chain I x a j τ hty
  have hst := GlobalTheory.CountSteps.steps I x
  have htop : G (2 * a + 1) = lamX I x := by
    have := hperp 0 (by omega)
    rw [Nat.sub_zero, h0] at this
    rw [this]
    ext y
    rw [mem_perpIn]
    refine ⟨fun h => h.1, fun h => ⟨h, fun s hs => ?_⟩⟩
    rw [(Submodule.mem_bot _).1 hs]
    simp [hf, Formalism.UG.hform]
  have hrk : ∀ p ≤ 2 * a + 1, rkK (G (2 * a + 1 - p)) + rkK (G p) = I.n := fun p hp => by
    rw [hperp p hp]
    exact ((GlobalTheory.Count.PerpStep.main I x).2.2.2 _ _ (hsat p) (hsat p) le_rfl).2.1
  obtain ⟨hfin, hcard⟩ := core_count I x a G h0 hmono hsat
    (fun p hp y => by rw [hperp p hp, mem_perpIn, htop]) hrk htop t ht
    (fun q hq N h1 h2 => by
      rw [hLt q (by omega), if_neg hq.ne] at h1 ⊢
      exact (hst _ (ht q)).2.2.2.2.2.2.2.1 N h1 h2)
    (fun p hp hne => by
      rw [hLe p hp] at hne ⊢
      exact (hst _ (ht p)).2.2.2.2.1 hne) de hde
  let e : I.GA → Matrix (Fin I.n) (Fin I.n) I.E := fun g =>
    if h : g ∈ I.GFset then (h.choose : GL (Fin I.n) I.E) else 0
  have hmap : Set.MapsTo e (nearSet I x de) (lowSet I x a G de) := fun g hg => by
    have hs := hg.1.choose_spec
    simp only [e, dif_pos hg.1]
    exact mem_lowSet I x de hde hde' a G t ht hta hLe hLt g hg _ hs.1 hs.2.1 hs.2.2
  have hinj : Set.InjOn e (nearSet I x de) := fun g hg g' hg' h => by
    have hs := hg.1.choose_spec
    have hs' := hg'.1.choose_spec
    simp only [e, dif_pos hg.1, dif_pos hg'.1] at h
    refine Prod.ext (funext fun v => Subtype.ext (Units.ext ?_)) (Subtype.ext (Units.ext ?_))
    · exact (hs.2.1 v).trans (h ▸ (hs'.2.1 v).symm)
    · exact hs.2.2.trans (h ▸ hs'.2.2.symm)
  refine ⟨hfin.of_injOn hmap hinj, ?_⟩
  have hle : (((nearSet I x de).ncard : ℕ) : ℝ) ≤ ((lowSet I x a G de).ncard : ℕ) := by
    exact_mod_cast Set.ncard_le_ncard_of_injOn e hmap hinj hfin
  refine hle.trans (hcard.trans ?_)
  rw [GlobalTheory.prod_first_blocks_by_layers a (fun q p => (1 + 2 * (2 * de) / (t q / t p)) ^ (dimB I a G q p * I.f))]
  have hτ : ∀ i, 0 < τ i := fun i => (hti i).1 ▸ ht i
  have r1 : ∀ i : Fin a, rho I G i = j i := fun i => by rw [rho, (hti i).2.2]; omega
  have r2 : ∀ i : Fin a, rho I G (2 * a - i) = j i := fun i => by
    have hi := i.2
    have e1 := hrk i (by omega)
    have e2 := hrk (i + 1) (by omega)
    have e3 := (hti i).2.2
    rw [show 2 * a + 1 - (i + 1) = 2 * a - i by omega] at e2
    rw [rho, show 2 * a - i + 1 = 2 * a + 1 - i by omega]
    omega
  have hsum : rkK (G a) = ∑ l, j l := by
    have key : ∀ m, m ≤ a → rkK (G m) = ∑ l ∈ Finset.range m, rho I G l := by
      intro m
      induction m with
      | zero => intro _; rw [h0]; simp [rkK]
      | succ m ih =>
        intro hm
        have e3 := (hti ⟨m, hm⟩).2.2
        have e4 := r1 ⟨m, hm⟩
        rw [Finset.sum_range_succ, ← ih (by omega)]
        dsimp only at e3 e4
        omega
    rw [key a le_rfl, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => r1 i
  have r3 : rho I G a = I.n - 2 * ∑ l, j l := by
    have e1 := hrk a (by omega)
    rw [show 2 * a + 1 - a = a + 1 by omega] at e1
    rw [rho]
    omega
  have hpos : ∀ q p m, 0 ≤ (1 + 2 * (2 * de) / (t q / t p)) ^ m := fun q p m => by
    have := ht q
    have := ht p
    positivity
  unfold layerProd
  refine mul_le_mul (Finset.prod_le_prod
      (fun i _ => Finset.prod_nonneg fun k _ => mul_nonneg (hpos _ _ _) (hpos _ _ _))
      fun i _ => Finset.prod_le_prod (fun k _ => mul_nonneg (hpos _ _ _) (hpos _ _ _)) fun k hk => ?_)
    (Finset.prod_le_prod (fun i _ => mul_nonneg (hpos _ _ _) (hpos _ _ _)) fun i _ => ?_)
    (Finset.prod_nonneg fun i _ => mul_nonneg (hpos _ _ _) (hpos _ _ _))
    (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun k _ => by
      have := hτ i
      have := hτ k
      positivity)
  · have hik : (i : ℕ) < k := (Finset.mem_filter.1 hk).2
    have hk' := k.2
    have := hτ i
    have := hτ k
    rw [dimB, dimB, if_neg (by omega), if_neg (by omega), r1, r2, r2, (hti i).1, (hti k).1, (hti k).2.1,
      div_inv_eq_mul]
    refine mul_le_mul (pow_le_pow_ratio hde (by positivity) ?_ _) (pow_le_pow_ratio hde (by positivity) ?_ _)
      (by positivity) (by positivity)
    · have : 0 < τ i / τ k := by positivity
      linarith
    · have : 0 < τ i * τ k := by positivity
      linarith
  · have hi := i.2
    have := hτ i
    rw [dimB, dimB, if_neg (by omega), if_pos (by omega), r2, r3, (hti i).1, hta, (hti i).2.1,
      div_inv_eq_mul]
    refine mul_le_mul (pow_le_pow_ratio hde (by positivity) (by linarith) _)
      (pow_le_pow_ratio hde (by positivity) (by nlinarith) _) (by positivity) (by positivity)
end GlobalTheory.NearCount
