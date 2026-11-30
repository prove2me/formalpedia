-- Prove2me | solution 1 for GlobalTheory.PropWU.tupleMass_not_good_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:55:31.989179+00:00
-- url     : https://prove2.me/submissions/d4025feb-5818-4017-ab51-7d0c46f3371c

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
import Theorems.hex_ba.hex_f3.Thm_GlobalTheory_PropWU_mass_not_hasPrimeFactor_le_five
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_2b.Thm_GlobalTheory_BadShare_good_iff
import Theorems.hex_40.hex_68.Thm_GlobalTheory_BadShare_mass_nonneg
import Theorems.hex_67.hex_31.Thm_GlobalTheory_BadShare_tupleMass_exists_le
import Theorems.hex_6f.hex_19.Thm_GlobalTheory_BadShare_tupleMass_forall
import Theorems.hex_9f.hex_bd.Thm_GlobalTheory_BadShare_tupleMass_le_add
import Theorems.hex_58.hex_a4.Thm_GlobalTheory_BadShare_tupleMass_single_le
import Theorems.hex_e1.hex_87.Thm_GlobalTheory_T_squarefreeLabelTorusMass_divisor_bound
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_T_squarefreeLabelTorusMass_hasDivisorOfDegree_le
import Theorems.hex_4c.hex_c3.Thm_GlobalTheory_T_squarefreeLabelTorusMass_rootsNotDistinct_le
import Theorems.hex_b6.hex_aa.Thm_P2M_GlobalTheory_T_mass_not_rootsAvoid_le__80e9465e9883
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
theorem _root_.solution (g : ℕ) [Fact g.Prime] (N m q d : ℕ) (ι : Type) [Fintype ι]
    (ch : ι → Fin m → (ZMod g)ˣ) (hN : 100 ≤ N) (hg : 2 ^ 12 ≤ g)
    (hq : q.Prime ∧ d.Prime ∧ q ≠ 2 ∧ d ≠ 2 ∧ q ≠ d ∧ 16 ≤ max q d ∧ 16 * q * d ∣ g - 1) :
    GlobalTheory.BadShare.tupleMass g N (fun F : ι → (ZMod g)[X] => ¬ GlobalTheory.BadShare.Good g N ch F) ≤
      23 * (Fintype.card ι : ℝ) * Real.log g / Real.sqrt g +
      2 * (Fintype.card ι : ℝ) * m * (1 / (4 * ((min q d : ℕ) : ℝ)) + (1 + Real.log N) / ((g : ℝ) - 1)) +
      (N : ℝ) / 2 * (7 / 8 : ℝ) ^ Fintype.card ι +
      Real.exp (-((Fintype.card ι : ℝ) / (5 * Real.log N))) := by
  have h1 := (GlobalTheory.T.squarefreeLabelTorusMass_divisor_bound g).1 N
  let B2 : (ι → (ZMod g)[X]) → Prop := fun F => ∃ v ∈ (Finset.univ : Finset ι), ¬ RootsApart g N (F v)
  let B3 : (ι → (ZMod g)[X]) → Prop := fun F => ∃ p ∈ (Finset.univ : Finset (ι × Fin m × Bool)),
    ¬ RootsAvoid g (if p.2.2 then ch p.1 p.2.1 else (ch p.1 p.2.1)⁻¹) (F p.1)
  let B4 : (ι → (ZMod g)[X]) → Prop := fun F => ∃ a ∈ Finset.Icc 1 (N / 2), ∀ v, HasDiv g a (F v)
  let B5 : (ι → (ZMod g)[X]) → Prop := fun F => ∀ v, ¬ HasPrimeFactor g N (F v)
  have u0 : tupleMass g N (fun F : ι → (ZMod g)[X] => ¬ Good g N ch F) ≤
      tupleMass g N (fun F => B2 F ∨ B3 F ∨ B4 F ∨ B5 F) + tupleMass g N (fun _ : ι → (ZMod g)[X] => False) := by
    refine tupleMass_le_add fun F hF hng => Or.inl ?_
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨c2, c3, c4, c5⟩ := hc
    refine hng (good_iff.2 ⟨hF, fun v => ?_, fun v j => ⟨?_, ?_⟩, ?_, ?_⟩)
    · by_contra h
      exact c2 ⟨v, Finset.mem_univ _, h⟩
    · by_contra h
      exact c3 ⟨(v, j, true), Finset.mem_univ _, by simpa using h⟩
    · by_contra h
      exact c3 ⟨(v, j, false), Finset.mem_univ _, by simpa using h⟩
    · rintro ⟨a, a1, a2, a3⟩
      exact c4 ⟨a, Finset.mem_Icc.2 ⟨a1, by omega⟩, a3⟩
    · by_contra h
      exact c5 fun v hv => h ⟨v, hv⟩
  have u00 : tupleMass g N (fun _ : ι → (ZMod g)[X] => False) = 0 := by
    unfold tupleMass; simp
  have u2 : tupleMass g N (fun F => B2 F ∨ B3 F ∨ B4 F ∨ B5 F) ≤
      tupleMass g N B2 + tupleMass g N (fun F => B3 F ∨ B4 F ∨ B5 F) := tupleMass_le_add fun _ _ h => h
  have u3 : tupleMass g N (fun F => B3 F ∨ B4 F ∨ B5 F) ≤
      tupleMass g N B3 + tupleMass g N (fun F => B4 F ∨ B5 F) := tupleMass_le_add fun _ _ h => h
  have u4 : tupleMass g N (fun F => B4 F ∨ B5 F) ≤
      tupleMass g N B4 + tupleMass g N B5 := tupleMass_le_add fun _ _ h => h
  have b2 : tupleMass g N B2 ≤ 23 * (Fintype.card ι : ℝ) * Real.log g / Real.sqrt g := by
    refine (tupleMass_exists_le _ fun v F => ¬ RootsApart g N (F v)).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun v _ =>
      (tupleMass_single_le h1 v fun f => ¬ RootsApart g N f).trans (GlobalTheory.T.squarefreeLabelTorusMass_rootsNotDistinct_le g N hg)).trans (le_of_eq ?_)
    rw [Finset.card_univ, nsmul_eq_mul]; ring
  have b3 : tupleMass g N B3 ≤ 2 * (Fintype.card ι : ℝ) * m *
      (1 / (4 * ((min q d : ℕ) : ℝ)) + (1 + Real.log N) / ((g : ℝ) - 1)) := by
    refine (tupleMass_exists_le _ fun (p : ι × Fin m × Bool) F =>
      ¬ RootsAvoid g (if p.2.2 then ch p.1 p.2.1 else (ch p.1 p.2.1)⁻¹) (F p.1)).trans ?_
    have key : ∀ (c : (ZMod g)ˣ) (v : ι), tupleMass g N (fun F : ι → (ZMod g)[X] => ¬ RootsAvoid g c (F v)) ≤
        1 / (4 * ((min q d : ℕ) : ℝ)) + (1 + Real.log N) / ((g : ℝ) - 1) := fun c v =>
      (tupleMass_single_le h1 v fun f => ¬ RootsAvoid g c f).trans (GlobalTheory.T.mass_not_rootsAvoid_le' g N q d c hq)
    refine (Finset.sum_le_card_nsmul _ _ _ fun p _ => key _ p.1).trans (le_of_eq ?_)
    rw [Finset.card_univ, nsmul_eq_mul]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring
  have b4 : tupleMass g N B4 ≤ (N : ℝ) / 2 * (7 / 8 : ℝ) ^ Fintype.card ι := by
    refine (tupleMass_exists_le _ fun a (F : ι → (ZMod g)[X]) => ∀ v, HasDiv g a (F v)).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((7 / 8 : ℝ) ^ Fintype.card ι) fun a ha => ?_).trans ?_
    · rw [Finset.mem_Icc] at ha
      refine (tupleMass_forall (fun _ : ι => HasDiv g a)).le.trans ?_
      rw [Finset.prod_const, Finset.card_univ]
      exact pow_le_pow_left₀ (mass_nonneg _ _) (GlobalTheory.T.squarefreeLabelTorusMass_hasDivisorOfDegree_le g N a (by omega) (by omega)) _
    · rw [Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Nat.cast_div_le (α := ℝ) (m := N) (n := 2)
  have b5 : tupleMass g N B5 ≤ Real.exp (-((Fintype.card ι : ℝ) / (5 * Real.log N))) := by
    have e := tupleMass_forall (g := g) (N := N) (fun (_ : ι) f => ¬ HasPrimeFactor g N f)
    refine e.le.trans ?_
    rw [Finset.prod_const, Finset.card_univ]
    have h2 : (mass g N fun f => ¬ HasPrimeFactor g N f) ≤ Real.exp (-(1 / (5 * Real.log N))) :=
      (mass_not_hasPrimeFactor_le_five g N hN).trans (Real.one_sub_le_exp_neg _)
    refine (pow_le_pow_left₀ (mass_nonneg _ _) h2 _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  linarith
end GlobalTheory.PropWU
