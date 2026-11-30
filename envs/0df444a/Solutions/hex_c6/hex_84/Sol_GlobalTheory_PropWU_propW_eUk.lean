-- Prove2me | solution 1 for GlobalTheory.PropWU.propW_eUk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:05:35.81319+00:00
-- url     : https://prove2.me/submissions/d4ed4d51-df17-4d1b-b7fd-06a37f210b73

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_StmtLocFOfCountsAll
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneSubTwoDivLeSquarefreeLabelMass
import Definitions.hex_6a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassRootsNotDistinctLe
import Definitions.hex_53.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MassNotRootsAvoidLe
import Definitions.hex_82.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassHasDivisorOfDegreeLe
import Definitions.hex_f6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassNoLargePrimeFactorLe
import Definitions.hex_30.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodSquarefreeLabelTuplesWeightGe
import Definitions.hex_b7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvFiveLogLeSumInvPrimesStatement
import Definitions.hex_1a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIdempotentLocalShareBadTuplesLe
import Theorems.hex_aa.hex_56.Thm_GlobalTheory_PropWU_eU_coeff_one_ne
import Theorems.hex_e6.hex_0f.Thm_GlobalTheory_PropWU_tupleMass_not_good_le
import Theorems.hex_e4.hex_84.Thm_GlobalTheory_PropWU_host_primes
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_50.hex_fa.Thm_Formalism_MainNotions_N_LocalShareBounds_sum_pi_single
import Theorems.hex_d3.hex_55.Thm_Formalism_MainNotions_N_LocalShareBounds_wtOf_off
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_43.hex_e7.Thm_GlobalTheory_BadShare_mem_sqSet
import Theorems.hex_ab.hex_0a.Thm_GlobalTheory_BadShare_tupleWeight_nonneg
import Theorems.hex_02.hex_ca.Thm_GlobalTheory_T_one_sub_two_div_le_squarefreeLabelMass
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
open Polynomial Classical
open GlobalTheory.BadShare
open GlobalTheory GlobalTheory.PropWU
namespace GlobalTheory.PropWU
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ), (∀ k, ψ₀ k ≠ 1) →
    Formalism.MainNotions.ArithmeticCylinders.admLq D → Formalism.MainNotions.ArithmeticCylinders.TieAdmG D → 100 ≤ D.R.r → (∀ k : Fin 2, 2 ^ 12 ≤ D.host.g k) →
    ∀ (k : Fin 2) (S : Finset (Formalism.MainNotions.ArithmeticCylinders.Tup D k)), (∀ t ∈ S, ¬ Formalism.MainNotions.ArithmeticCylinders.goodAt D k t) →
    Formalism.MainNotions.ArithmeticCylinders.locShare D (fun k _ => Formalism.MainNotions.ArithmeticCylinders.eUk D k (ψ₀ k)) k S ≤
      3 * (D.R.f : ℝ) / (D.host.g k : ℝ) + 23 * (D.R.f : ℝ) * Real.log (D.host.g k : ℝ) / Real.sqrt (D.host.g k : ℝ) +
      2 * (D.R.f : ℝ) * (D.R.m : ℝ) * (1 / (4 * ((min D.host.q D.host.d : ℕ) : ℝ)) +
        (1 + Real.log (D.R.r : ℝ)) / ((D.host.g k : ℝ) - 1)) +
      (D.R.r : ℝ) / 2 * (7 / 8 : ℝ) ^ D.R.f + Real.exp (-(D.R.f : ℝ) / (5 * Real.log (D.R.r : ℝ))) := by
  intro D ψ₀ hψ hA _hT hr hg k S hS
  haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  obtain ⟨S0, hmem, hsum⟩ := D.ntypes.eSer_sum k
  obtain ⟨hA0, hA1, -, -⟩ := hA k (ψ₀ k) (hψ k)
  set w : (ZMod (D.host.g k))[X] → ℝ := fun f => Formalism.MainNotions.ArithmeticCylinders.wtOf D k (Formalism.MainNotions.ArithmeticCylinders.eUk D k (ψ₀ k)) f with hw
  have hw0 : ∀ f, 0 ≤ w f := fun f => (hA0 f).1
  have hcoef : ((Formalism.MainNotions.ArithmeticCylinders.eUk D k (ψ₀ k)).coeff 1).re ≠ 0 := eU_coeff_one_ne _ _ _
  have htot : ∑ f ∈ S0, w f = 1 := by
    simp only [hw]
    unfold Formalism.MainNotions.ArithmeticCylinders.wtOf
    rw [← Finset.sum_div]
    have h : ∑ f ∈ S0, ((Formalism.MainNotions.ArithmeticCylinders.eUk D k (ψ₀ k) * D.ntypes.eSer k f).coeff 1).re =
        ((Formalism.MainNotions.ArithmeticCylinders.eUk D k (ψ₀ k)).coeff 1).re := by
      rw [← Complex.re_sum, ← Finsupp.finsetSum_apply, ← MonoidAlgebra.coeff_sum, ← Finset.mul_sum, hsum, mul_one]
    rw [h, div_self hcoef]
  have hoff : ∀ f, f ∉ S0 → w f = 0 := fun f hf =>
    Formalism.MainNotions.N.LocalShareBounds.wtOf_off k _ _ fun h => hf ((hmem f).2 h)
  have hsqS : ∀ f, f ∈ sqSet (D.host.g k) D.R.r ↔ f ∈ S0 ∧ Squarefree f := by
    intro f; rw [mem_sqSet, hmem]; tauto
  have hwsq : ∀ f ∈ sqSet (D.host.g k) D.R.r, w f = ((torusCard (D.host.g k) f : ℕ) : ℝ)⁻¹ := by
    intro f hf
    obtain ⟨h1, h2⟩ := (hsqS f).1 hf
    have hl := (hmem f).1 h1
    simp only [hw]
    rw [hA1 f hl h2, one_div]
    congr 1
    unfold torusCard degType
    rw [Multiset.map_map, Nat.cast_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun P _ => ?_
    simp only [Function.comp_apply]
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (D.host.g_prime k).pos), Nat.cast_pow, Nat.cast_one]
  have hmass : mass (D.host.g k) D.R.r (fun _ => True) = ∑ f ∈ S0.filter Squarefree, w f := by
    unfold mass
    refine Finset.sum_congr (by ext f; simp [hsqS]) fun f hf => (hwsq f ?_).symm
    rw [hsqS]; exact Finset.mem_filter.1 hf
  have hnsq : ∑ f ∈ S0.filter (fun f => ¬ Squarefree f), w f ≤ 2 / (D.host.g k : ℝ) := by
    have e1 := Finset.sum_filter_add_sum_filter_not S0 Squarefree w
    have e2 := GlobalTheory.T.one_sub_two_div_le_squarefreeLabelMass (D.host.g k) D.R.r
    linarith

  have hw1 : ∀ _v : D.nd.PlG k, ∑ f ∈ S0, w f ≤ 1 := fun _ => htot.le
  have hq := host_primes D k hr
  have hTM := tupleMass_not_good_le (D.host.g k) D.R.r D.R.m D.host.q D.host.d (D.nd.PlG k) (D.nd.chiT k) hr
    (hg k) hq
  rw [D.nd.card_PlG k] at hTM
  have hF0 : ∀ t : Formalism.MainNotions.ArithmeticCylinders.Tup D k, 0 ≤ ∏ v, w (t v) := fun t => Finset.prod_nonneg fun v _ => hw0 _
  have hite : ∀ (p : Prop) [Decidable p] (t : Formalism.MainNotions.ArithmeticCylinders.Tup D k), 0 ≤ (if p then ∏ v, w (t v) else 0) := by
    intro p _ t; split_ifs
    · exact hF0 t
    · exact le_rfl
  show ∑ t ∈ S, ∏ v, w (t v) ≤ _
  have h1 : ∑ t ∈ S, ∏ v, w (t v) = ∑ t ∈ S.filter (fun t => ∀ v, t v ∈ S0), ∏ v, w (t v) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · rfl
    · push Not at ht
      obtain ⟨v, hv⟩ := ht
      exact Finset.prod_eq_zero (Finset.mem_univ v) (hoff _ hv)
  have hsplit : ∀ t : Formalism.MainNotions.ArithmeticCylinders.Tup D k, ∏ v, w (t v) ≤
      ∑ v, (if ¬ Squarefree (t v) then ∏ v, w (t v) else 0) +
        (if ∀ v, Squarefree (t v) then ∏ v, w (t v) else 0) := by
    intro t
    have hs0 := Finset.sum_nonneg (s := Finset.univ) fun v (_ : v ∈ Finset.univ) =>
      hite (¬ Squarefree (t v)) t
    by_cases h : ∀ v, Squarefree (t v)
    · rw [if_pos h]; linarith
    · push Not at h
      obtain ⟨v, hv⟩ := h
      rw [if_neg (fun h => hv (h v))]
      have := Finset.single_le_sum (f := fun v => if ¬ Squarefree (t v) then ∏ v, w (t v) else 0)
        (fun v _ => hite _ t) (Finset.mem_univ v)
      simp only [if_pos hv] at this
      linarith
  set S' := S.filter (fun t => ∀ v, t v ∈ S0) with hS'
  have hA : ∑ t ∈ S', ∑ v, (if ¬ Squarefree (t v) then ∏ v, w (t v) else 0) ≤
      (D.R.f : ℝ) * (2 / (D.host.g k : ℝ)) := by
    have hsub : S' ⊆ Fintype.piFinset (fun _ : D.nd.PlG k => S0) := by
      intro t ht; rw [Fintype.mem_piFinset]; exact (Finset.mem_filter.1 ht).2
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ =>
      Finset.sum_nonneg fun v _ => hite _ t).trans ?_
    rw [Finset.sum_comm]
    calc _ ≤ ∑ v : D.nd.PlG k, ∑ f ∈ S0.filter (fun f => ¬ Squarefree f), w f :=
          Finset.sum_le_sum fun v _ => Formalism.MainNotions.N.LocalShareBounds.sum_pi_single S0 (fun _ f => w f)
            (fun _ f => hw0 f) hw1 v (fun f => ¬ Squarefree f)
      _ ≤ ∑ v : D.nd.PlG k, 2 / (D.host.g k : ℝ) := Finset.sum_le_sum fun v _ => hnsq
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, D.nd.card_PlG k, nsmul_eq_mul]
  have hB : ∑ t ∈ S', (if ∀ v, Squarefree (t v) then ∏ v, w (t v) else 0) ≤
      tupleMass (D.host.g k) D.R.r (fun F : D.nd.PlG k → (ZMod (D.host.g k))[X] =>
        ¬ Good (D.host.g k) D.R.r (D.nd.chiT k) F) := by
    rw [← Finset.sum_filter]
    have eT : tupleMass (D.host.g k) D.R.r (fun F : D.nd.PlG k → (ZMod (D.host.g k))[X] =>
        ¬ Good (D.host.g k) D.R.r (D.nd.chiT k) F) =
        ∑ F ∈ (Fintype.piFinset fun _ : D.nd.PlG k => sqSet (D.host.g k) D.R.r).filter
          (fun F => ¬ Good (D.host.g k) D.R.r (D.nd.chiT k) F),
          ∏ v, ((torusCard (D.host.g k) (F v) : ℕ) : ℝ)⁻¹ := by
      unfold tupleMass
      rw [Finset.sum_filter]
      congr!
    rw [eT]
    have hin : ∀ t ∈ S'.filter (fun t => ∀ v, Squarefree (t v)), ∀ v, t v ∈ sqSet (D.host.g k) D.R.r := by
      intro t ht v
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
      exact (hsqS _).2 ⟨(Finset.mem_filter.1 h1).2 v, h2 v⟩
    calc ∑ t ∈ S'.filter (fun t => ∀ v, Squarefree (t v)), ∏ v, w (t v)
        = ∑ t ∈ S'.filter (fun t => ∀ v, Squarefree (t v)),
            ∏ v, ((torusCard (D.host.g k) (t v) : ℕ) : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun t ht => Finset.prod_congr rfl fun v _ => hwsq _ (hin t ht v)
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ => tupleWeight_nonneg t
          intro t ht
          refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 (hin t ht), ?_⟩
          have := hS t (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).1
          exact this
  have hmain : ∑ t ∈ S', ∏ v, w (t v) ≤ (D.R.f : ℝ) * (2 / (D.host.g k : ℝ)) +
      tupleMass (D.host.g k) D.R.r (fun F : D.nd.PlG k → (ZMod (D.host.g k))[X] =>
        ¬ Good (D.host.g k) D.R.r (D.nd.chiT k) F) := by
    calc _ ≤ ∑ t ∈ S', (∑ v, (if ¬ Squarefree (t v) then ∏ v, w (t v) else 0) +
          (if ∀ v, Squarefree (t v) then ∏ v, w (t v) else 0)) := Finset.sum_le_sum fun t _ => hsplit t
      _ = _ := Finset.sum_add_distrib
      _ ≤ _ := add_le_add hA hB
  have hgpos : (0 : ℝ) < D.host.g k := by exact_mod_cast (D.host.g_prime k).pos
  have hfg : 0 ≤ (D.R.f : ℝ) / (D.host.g k : ℝ) := by positivity
  have e1 : (D.R.f : ℝ) * (2 / (D.host.g k : ℝ)) = 2 * ((D.R.f : ℝ) / (D.host.g k : ℝ)) := by ring
  have e2 : 3 * (D.R.f : ℝ) / (D.host.g k : ℝ) = 3 * ((D.R.f : ℝ) / (D.host.g k : ℝ)) := by ring
  have e3 : -(D.R.f : ℝ) / (5 * Real.log (D.R.r : ℝ)) = -((D.R.f : ℝ) / (5 * Real.log (D.R.r : ℝ))) := neg_div _ _
  rw [h1, e2, e3]
  linarith
end GlobalTheory.PropWU
