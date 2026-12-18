-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.sec56_complement_paired_bound
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:43:54.347986+00:00
-- url     : https://prove2.me/submissions/f7d5e2f2-b24e-43d5-96b6-f9fc53b2a786

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56
import Theorems.hex_7a.hex_19.Thm_TuzaBelowEightThirds_TuzaEndToEnd_LexTriple_each_paired_root_at_most_one_source
import Theorems.hex_6b.hex_55.Thm_TuzaBelowEightThirds_TuzaEndToEnd_LexTriple_card_links_eq_card_touchedPairedRoots
import Theorems.hex_aa.hex_1e.Thm_TuzaBelowEightThirds_TuzaEndToEnd_regional_bound

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem solution {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {R_rep : Finset (Finset V)}
    (hRep_sub : R_rep ⊆ Q_L_priv lt)
    (w : { q // q ∈ sec56_T lt } → Bool) :
    let v : ℤ := (R_rep ∩ links lt.O lt.A lt.Q).card
    let v_T_ex : ℤ := ((sec56_T lt \ R_rep) ∩ links lt.O lt.A lt.Q).card
    let u : ℤ := (touchedPairedRoots lt.O lt.A lt.Q).card
    let t : ℤ := 3 * (lt.O.card : ℤ) - tau G - lt.A.card
    (sec56_freeMovingEdges lt w ∩ packEdges (pairedRoots lt.O lt.A)).card ≤
      t - u + v + v_T_ex := by
  classical
  intro v v_T_ex u t
  let w_bar : { q // q ∈ sec56_T lt } → Bool := fun q => !(w q)
  let S_bar := sec56_flippedOf lt w_bar
  have hS_bar : S_bar ⊆ Q_L lt := sec56_flippedOf_subset_Q_L lt w_bar
  let lt_bar := sec56_switchedLex lt hS_bar
  let Q_bar := sec56_switchedQ lt S_bar
  have hQ_bar_eq : lt_bar.Q = Q_bar := sec56_Q_switchedP_eq lt hS_bar
  have hreg : tau G + lt.A.card + (touchedPairedRoots lt.O lt.A Q_bar).card ≤ 3 * lt.O.card := by
    have h := regional_bound lt_bar.valid.O_pack lt_bar.O_card_eq_nu lt_bar.valid.A_pack
      lt_bar.valid.A_one_blue lt_bar.Q_pack_H (fun q hq => (mem_Q_iff.mp hq).2)
    rw [hQ_bar_eq] at h
    exact h
  -- Partition `links lt.O lt.A lt.Q` into `sec56_T ∩ links` and `links \ sec56_T`.
  let L_all := links lt.O lt.A lt.Q
  let L_nonT := L_all \ sec56_T lt
  have hL_all_card : L_all.card = (touchedPairedRoots lt.O lt.A lt.Q).card :=
    lt.card_links_eq_card_touchedPairedRoots
  have hR_sub_T : R_rep ⊆ sec56_T lt := hRep_sub.trans Finset.subset_union_left
  have hv_sum : (R_rep ∩ L_all).card + ((sec56_T lt \ R_rep) ∩ L_all).card =
      (sec56_T lt ∩ L_all).card := by
    have hd : Disjoint (R_rep ∩ L_all) ((sec56_T lt \ R_rep) ∩ L_all) :=
      Finset.sdiff_disjoint.symm.mono Finset.inter_subset_left Finset.inter_subset_left
    have hu : (R_rep ∩ L_all) ∪ ((sec56_T lt \ R_rep) ∩ L_all) = sec56_T lt ∩ L_all := by
      rw [← Finset.union_inter_distrib_right, Finset.union_sdiff_of_subset hR_sub_T]
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hL_split : (sec56_T lt ∩ L_all).card + L_nonT.card = L_all.card := by
    have hd : Disjoint (sec56_T lt ∩ L_all) L_nonT := by
      rw [Finset.disjoint_left]; intro q h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hu : (sec56_T lt ∩ L_all) ∪ L_nonT = L_all := by
      ext q; simp only [L_nonT, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hq : q ∈ sec56_T lt <;> simp [hq]
    rw [← Finset.card_union_of_disjoint hd, hu]
  -- Map 1: free moving edges on paired roots -> touched paired roots of `Q_bar`.
  let E_fp := sec56_freeMovingEdges lt w ∩ packEdges (pairedRoots lt.O lt.A)
  have hE_fp_owner : ∀ e ∈ E_fp,
      ∃ R ∈ pairedRoots lt.O lt.A, e ∈ triEdges R := by
    intro e he
    exact mem_packEdges_iff.mp (Finset.mem_inter.mp he).2
  have hE_fp_src : ∀ e ∈ E_fp,
      ∃ q ∈ sec56_T lt, ∃ hq : q ∈ sec56_T lt,
        let q_bar := if w_bar ⟨q, hq⟩ = true then singlePage lt q else q
        q_bar ∈ Q_bar ∧ e ∈ triEdges q_bar := by
    intro e he
    have heF := (Finset.mem_inter.mp he).1
    obtain ⟨q, hqT, heq⟩ := Finset.mem_biUnion.mp heF
    simp only [hqT, ↓reduceDIte] at heq
    refine ⟨q, hqT, hqT, ?_⟩
    cases hw : w ⟨q, hqT⟩
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at heq
      have hwb : w_bar ⟨q, hqT⟩ = true := by simp [w_bar, hw]
      simp only [hwb, ↓reduceIte]
      refine ⟨Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (sec56_mem_flippedOf_iff.mpr ⟨hqT, hwb⟩)), ?_⟩
      exact (Finset.mem_sdiff.mp heq).1
    · simp only [hw, ↓reduceIte] at heq
      have hwb : w_bar ⟨q, hqT⟩ = false := by simp [w_bar, hw]
      simp only [hwb, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨sec56_T_subset_Q lt hqT, ?_⟩),
        sourceGates_subset_triEdges lt.O q heq⟩
      intro hmem
      have hwt := (sec56_mem_flippedOf_iff.mp hmem).2
      rw [hwb] at hwt
      exact Bool.false_ne_true hwt
  let phi1 : Sym2 V → Finset V := fun e =>
    if h : e ∈ E_fp then Classical.choose (hE_fp_owner e h) else ∅
  have hphi1_spec : ∀ e (he : e ∈ E_fp),
      phi1 e ∈ pairedRoots lt.O lt.A ∧ e ∈ triEdges (phi1 e) := by
    intro e he
    simpa only [phi1, he, ↓reduceDIte] using Classical.choose_spec (hE_fp_owner e he)
  have hphi1_mem : ∀ e ∈ E_fp, phi1 e ∈ touchedPairedRoots lt.O lt.A Q_bar := by
    intro e he
    have ⟨hRp, heR⟩ := hphi1_spec e he
    obtain ⟨q, _, hqT, hqb, heqb⟩ := hE_fp_src e he
    exact mem_touchedPairedRoots_iff.mpr
      ⟨hRp, _, hqb, Finset.not_disjoint_iff.mpr ⟨e, heqb, heR⟩⟩
  have hphi1_inj : Set.InjOn phi1 (E_fp : Set (Sym2 V)) := by
    intro e₁ h1 e₂ h2 hEq
    have h1' : e₁ ∈ E_fp := Finset.mem_coe.mp h1
    have h2' : e₂ ∈ E_fp := Finset.mem_coe.mp h2
    have ⟨hRp1, he1R⟩ := hphi1_spec e₁ h1'
    have ⟨_, he2R⟩ := hphi1_spec e₂ h2'
    rw [← hEq] at he2R
    obtain ⟨q₁, _, hq1T, hqb1, he1qb⟩ := hE_fp_src e₁ h1'
    obtain ⟨q₂, _, hq2T, hqb2, he2qb⟩ := hE_fp_src e₂ h2'
    have hqb_eq : (if w_bar ⟨q₁, hq1T⟩ = true then singlePage lt q₁ else q₁) =
        (if w_bar ⟨q₂, hq2T⟩ = true then singlePage lt q₂ else q₂) :=
      lt_bar.each_paired_root_at_most_one_source hRp1
        (show _ ∈ lt_bar.Q by rw [hQ_bar_eq]; exact hqb1)
        (show _ ∈ lt_bar.Q by rw [hQ_bar_eq]; exact hqb2)
        (Finset.not_disjoint_iff.mpr ⟨e₁, he1qb, he1R⟩)
        (Finset.not_disjoint_iff.mpr ⟨e₂, he2qb, he2R⟩)
    rw [← hqb_eq] at he2qb
    let Q1 := if w_bar ⟨q₁, hq1T⟩ = true then singlePage lt q₁ else q₁
    have hQ1_card : Q1.card = 3 := (lt_bar.Q_pack_G.1 Q1 (hQ_bar_eq.symm ▸ hqb1)).card_eq
    have hR1_card : (phi1 e₁).card = 3 :=
      (lt.valid.O_pack.1 _ (pairedRoots_subset lt.O lt.A hRp1)).card_eq
    have hQ1_ne_R1 : Q1 ≠ phi1 e₁ := by
      intro hE
      have h1r := (mem_Q_iff.mp (hQ_bar_eq.symm ▸ hqb1)).2
      have h0r := redCount_of_mem (pairedRoots_subset lt.O lt.A hRp1)
      change redCount lt.O Q1 = 1 at h1r
      rw [hE] at h1r
      omega
    by_contra hene
    exact hQ1_ne_R1 (eq_of_two_edges_in_tri hQ1_card hR1_card hene he1qb he2qb he1R he2R)
  -- Map 2: original links outside `sec56_T` -> touched paired roots of `Q_bar`.
  have hL_nonT_root : ∀ q ∈ L_nonT,
      ∃ R ∈ pairedRoots lt.O lt.A, ¬ Disjoint (triEdges q) (triEdges R) := fun q hq =>
    (mem_links_iff.mp (Finset.mem_sdiff.mp hq).1).2
  let phi2 : Finset V → Finset V := fun q =>
    if h : q ∈ L_nonT then Classical.choose (hL_nonT_root q h) else ∅
  have hphi2_spec : ∀ q (hq : q ∈ L_nonT),
      phi2 q ∈ pairedRoots lt.O lt.A ∧ ¬ Disjoint (triEdges q) (triEdges (phi2 q)) := by
    intro q hq
    simpa only [phi2, hq, ↓reduceDIte] using Classical.choose_spec (hL_nonT_root q hq)
  have hL_nonT_sub_Qbar : L_nonT ⊆ Q_bar := by
    intro q hq
    rw [Finset.mem_sdiff] at hq
    refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(mem_links_iff.mp hq.1).1, ?_⟩)
    intro hmem
    exact hq.2 (sec56_flippedOf_subset_T lt w_bar hmem)
  have hphi2_mem : ∀ q ∈ L_nonT, phi2 q ∈ touchedPairedRoots lt.O lt.A Q_bar := by
    intro q hq
    have ⟨hRp, hnd⟩ := hphi2_spec q hq
    exact mem_touchedPairedRoots_iff.mpr ⟨hRp, q, hL_nonT_sub_Qbar hq, hnd⟩
  have hphi2_inj : Set.InjOn phi2 (L_nonT : Set (Finset V)) := by
    intro q₁ h1 q₂ h2 hEq
    have h1' : q₁ ∈ L_nonT := Finset.mem_coe.mp h1
    have h2' : q₂ ∈ L_nonT := Finset.mem_coe.mp h2
    have ⟨hRp1, hm1⟩ := hphi2_spec q₁ h1'
    have ⟨_, hm2⟩ := hphi2_spec q₂ h2'
    exact lt.each_paired_root_at_most_one_source hRp1
      (mem_links_iff.mp (Finset.mem_sdiff.mp h1').1).1
      (mem_links_iff.mp (Finset.mem_sdiff.mp h2').1).1 hm1 (hEq ▸ hm2)
  -- Disjointness of `E_fp.image phi1` and `L_nonT.image phi2`.
  have hdisj_imgs : Disjoint (E_fp.image phi1) (L_nonT.image phi2) := by
    rw [Finset.disjoint_left]
    intro R h1 h2
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨q₂, hq2, hEq⟩ := Finset.mem_image.mp h2
    have ⟨hRp, heR⟩ := hphi1_spec e he
    have ⟨_, hm2⟩ := hphi2_spec q₂ hq2
    rw [hEq] at hm2
    obtain ⟨q₁, _, hq1T, hqb1, heqb1⟩ := hE_fp_src e he
    have hqb_eq : (if w_bar ⟨q₁, hq1T⟩ = true then singlePage lt q₁ else q₁) = q₂ :=
      lt_bar.each_paired_root_at_most_one_source hRp
        (show _ ∈ lt_bar.Q by rw [hQ_bar_eq]; exact hqb1)
        (show _ ∈ lt_bar.Q by rw [hQ_bar_eq]; exact hL_nonT_sub_Qbar hq2)
        (Finset.not_disjoint_iff.mpr ⟨e, heqb1, heR⟩) hm2
    cases hwb : w_bar ⟨q₁, hq1T⟩
    · simp only [hwb, Bool.false_eq_true, ↓reduceIte] at hqb_eq
      exact (Finset.mem_sdiff.mp hq2).2 (hqb_eq ▸ hq1T)
    · simp only [hwb, ↓reduceIte] at hqb_eq
      have hq1S : q₁ ∈ singleSources lt := sec56_T_subset_single lt hq1T
      obtain ⟨f, hf⟩ := Finset.card_pos.mp (by rw [card_singleSides hq1S]; omega : 0 < (singleSides lt q₁).card)
      have hf_notK := (Finset.mem_sdiff.mp (singleSides_subset_freeBlue hq1S hf)).2
      have hf_tri : f ∈ triEdges q₂ := hqb_eq ▸ (Finset.mem_sdiff.mp hf).1
      exact hf_notK (mem_packEdges_iff.mpr
        ⟨q₂, lt.Q_subset_K (mem_links_iff.mp (Finset.mem_sdiff.mp hq2).1).1, hf_tri⟩)
  have hsub_touched : E_fp.image phi1 ∪ L_nonT.image phi2 ⊆ touchedPairedRoots lt.O lt.A Q_bar := by
    refine Finset.union_subset ?_ ?_
    · intro R hR; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hR; exact hphi1_mem e he
    · intro R hR; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hR; exact hphi2_mem q hq
  have hcard_le : E_fp.card + L_nonT.card ≤ (touchedPairedRoots lt.O lt.A Q_bar).card := by
    have h := Finset.card_le_card hsub_touched
    rw [Finset.card_union_of_disjoint hdisj_imgs,
      Finset.card_image_of_injOn hphi1_inj, Finset.card_image_of_injOn hphi2_inj] at h
    exact h
  change (E_fp.card : ℤ) ≤ t - u + v + v_T_ex
  dsimp only [L_all] at hv_sum hL_split hL_all_card
  omega
