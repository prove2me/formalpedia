-- Prove2me | solution 1 for P06B_ConnectedCNFExactBackdoorSeparation
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T05:20:33.405668+00:00
-- url     : https://prove2.me/submissions/0fb7b618-828c-4082-9b91-295959609828

import Definitions.hex_0f.hex_be.Def_P06B_ConnectedCNF
import Theorems.hex_ab.hex_b8.Thm_P06B_IndependentGadgetExactStrongSet
import Theorems.hex_02.hex_a1.Thm_P06B_IndependentAdaptiveExactCost
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace P06BConnected


theorem equalClauses_iff {t : ℕ} (ρ : Assignment t) (i j : Fin t) :
    equalClauses ρ i j ↔ ρ (i, 0) = ρ (j, 0) := by
  cases hi : ρ (i, 0) <;> cases hj : ρ (j, 0) <;>
    simp [equalClauses, clauseSat, linkLeft, linkRight, litValue, hi, hj]

theorem unequalClauses_iff {t : ℕ} (ρ : Assignment t) (i j : Fin t) :
    unequalClauses ρ i j ↔ ρ (i, 0) ≠ ρ (j, 0) := by
  cases hi : ρ (i, 0) <;> cases hj : ρ (j, 0) <;>
    simp [unequalClauses, clauseSat, unequalLeft, unequalRight, litValue, hi, hj]


theorem every_center_assignment_extends {t : ℕ} (a : Fin t → Bool) :
    wideSatisfied (extendCenters a) ∧
      (∀ i, extendCenters a (i, 0) = a i) := by
  constructor
  · intro i
    simp [clauseSat, wideLeft, wideRight, litValue, extendCenters]
  · intro i
    simp [extendCenters]


theorem canonical_satisfies {t : ℕ} :
    wideSatisfied (@canonical t) ∧ chainEqual (@canonical t) := by
  constructor
  · intro i
    simp [clauseSat, wideLeft, wideRight, litValue, canonical]
  · intro n hn
    rw [equalClauses_iff]
    rfl

theorem chain_centers_equal {t : ℕ} (ht : 0 < t) (ρ : Assignment t)
    (hchain : chainEqual ρ) (i : Fin t) :
    ρ (i, 0) = ρ (⟨0, ht⟩, 0) := by
  have h : ∀ n : ℕ, ∀ hn : n < t,
      ρ (⟨n, hn⟩, 0) = ρ (⟨0, ht⟩, 0) := by
    intro n
    induction n with
    | zero => intro hn; rfl
    | succ n ih =>
      intro hn
      have hprev : n < t := by omega
      have hlink := (equalClauses_iff ρ ⟨n, hprev⟩ ⟨n + 1, hn⟩).mp (hchain n hn)
      exact hlink.symm.trans (ih hprev)
  exact h i.val i.isLt


theorem raw_left_width_bridge {t : ℕ} (q ρ : Assignment t) (i : Fin t) :
    residualWidth (rawRestrict q ρ (wideLeft i)) =
      P06BFixed.residualWidth
        (P06BFixed.rawRestrict (localSelected q i) (localAssignment ρ i)
          P06BFixed.leftClause) := by
  cases h0 : q (i, 0) <;> cases h1 : q (i, 1) <;>
    cases h2 : q (i, 2) <;> cases h3 : q (i, 3) <;>
    simp [rawRestrict, residualWidth, wideLeft, localSelected, localAssignment,
      P06BFixed.rawRestrict, P06BFixed.residualWidth, P06BFixed.leftClause,
      h0, h1, h2, h3] <;> split_ifs <;> rfl

theorem raw_right_width_bridge {t : ℕ} (q ρ : Assignment t) (i : Fin t) :
    residualWidth (rawRestrict q ρ (wideRight i)) =
      P06BFixed.residualWidth
        (P06BFixed.rawRestrict (localSelected q i) (localAssignment ρ i)
          P06BFixed.rightClause) := by
  cases h0 : q (i, 0) <;> cases h4 : q (i, 4) <;>
    cases h5 : q (i, 5) <;> cases h6 : q (i, 6) <;>
    simp [rawRestrict, residualWidth, wideRight, localSelected, localAssignment,
      P06BFixed.rawRestrict, P06BFixed.residualWidth, P06BFixed.rightClause,
      h0, h4, h5, h6] <;> split_ifs <;> rfl


theorem globalWideGood_iff_blocks {t : ℕ} (q ρ : Assignment t) :
    globalWideGood q ρ ↔
      P06BAdaptiveRelease.familyGood (localSelected q) (localAssignment ρ) := by
  simp [globalWideGood, P06BAdaptiveRelease.familyGood,
    P06BAdaptiveRelease.localGood, raw_left_width_bridge, raw_right_width_bridge]

theorem raw_width_never_increases {t : ℕ} (q ρ : Assignment t) (c : Clause t) :
    residualWidth (rawRestrict q ρ c) ≤ c.length := by
  unfold rawRestrict
  split
  · simp [residualWidth]
  · simp only [residualWidth]
    exact List.length_filter_le ..

theorem connecting_clauses_stay_short {t : ℕ} (q ρ : Assignment t)
    (i j : Fin t) :
    residualWidth (rawRestrict q ρ (linkLeft i j)) ≤ 2 ∧
    residualWidth (rawRestrict q ρ (linkRight i j)) ≤ 2 ∧
    residualWidth (rawRestrict q ρ (unequalLeft i j)) ≤ 2 ∧
    residualWidth (rawRestrict q ρ (unequalRight i j)) ≤ 2 := by
  exact ⟨(raw_width_never_increases q ρ (linkLeft i j)).trans (by simp [linkLeft]),
    (raw_width_never_increases q ρ (linkRight i j)).trans (by simp [linkRight]),
    (raw_width_never_increases q ρ (unequalLeft i j)).trans (by simp [unequalLeft]),
    (raw_width_never_increases q ρ (unequalRight i j)).trans (by simp [unequalRight])⟩


theorem base_clauses_width_four {t : ℕ} (c : Clause t) (hc : baseClause c) :
    c.length ≤ 4 := by
  rcases hc with ⟨i, rfl | rfl⟩ | ⟨n, hn, rfl | rfl⟩ <;>
    simp [wideLeft, wideRight, linkLeft, linkRight]


theorem formulaSat_iff {t : ℕ} (ρ : Assignment t) :
    formulaSat ρ ↔ wideSatisfied ρ ∧ chainEqual ρ := by
  constructor
  · intro h
    constructor
    · intro i
      exact ⟨h (wideLeft i) (Or.inl ⟨i, Or.inl rfl⟩),
        h (wideRight i) (Or.inl ⟨i, Or.inr rfl⟩)⟩
    · intro n hn
      exact ⟨h (linkLeft ⟨n, by omega⟩ ⟨n + 1, hn⟩)
          (Or.inr ⟨n, hn, Or.inl rfl⟩),
        h (linkRight ⟨n, by omega⟩ ⟨n + 1, hn⟩)
          (Or.inr ⟨n, hn, Or.inr rfl⟩)⟩
  · rintro ⟨hwide, hchain⟩ c hc
    rcases hc with ⟨i, rfl | rfl⟩ | ⟨n, hn, rfl | rfl⟩
    · exact (hwide i).1
    · exact (hwide i).2
    · exact (hchain n hn).1
    · exact (hchain n hn).2


theorem satGood_iff_wide {t : ℕ} (q ρ : Assignment t) :
    satGood q ρ ↔ globalWideGood q ρ := by
  constructor
  · intro h i
    exact ⟨h (wideLeft i) (Or.inl ⟨i, Or.inl rfl⟩),
      h (wideRight i) (Or.inl ⟨i, Or.inr rfl⟩)⟩
  · intro h c hc
    rcases hc with ⟨i, rfl | rfl⟩ | ⟨n, hn, rfl | rfl⟩
    · exact (h i).1
    · exact (h i).2
    · exact (connecting_clauses_stay_short q ρ ⟨n, by omega⟩ ⟨n + 1, hn⟩).1
    · exact (connecting_clauses_stay_short q ρ ⟨n, by omega⟩ ⟨n + 1, hn⟩).2.1

theorem unsatGood_iff_sat {t : ℕ} (ht : 0 < t) (q ρ : Assignment t) :
    unsatGood ht q ρ ↔ satGood q ρ := by
  constructor
  · exact And.left
  · intro h
    have hc := connecting_clauses_stay_short q ρ ⟨0, ht⟩ ⟨t - 1, by omega⟩
    exact ⟨h, hc.2.2.1, hc.2.2.2⟩


@[simp] theorem localSelected_fromFamily {t : ℕ} (a : Fin t → Fin 7 → Bool) :
    localSelected (fromFamily a) = a := by
  funext i v
  rfl

theorem globalStrong_iff_blocks {t : ℕ} (q : Assignment t) :
    globalStrong q ↔ P06BFixed.localFamilyStrong (localSelected q) := by
  constructor
  · intro h i ρ
    let full : Assignment t := fun v => ρ v.2
    have hg := (globalWideGood_iff_blocks q full).mp ((satGood_iff_wide q full).mp (h full))
    exact hg i
  · intro h ρ
    apply (satGood_iff_wide q ρ).mpr
    apply (globalWideGood_iff_blocks q ρ).mpr
    intro i
    exact h i (localAssignment ρ i)


theorem adjacent_center_private {t : ℕ} (i : Fin t) (v : Fin 7) (hv : v ≠ 0) :
    adjacent (i, 0) (i, v) := by
  fin_cases v
  · exact (hv rfl).elim
  · exact ⟨by simp, wideLeft i, Or.inl ⟨i, Or.inl rfl⟩,
      ⟨true, by simp [wideLeft]⟩, ⟨true, by simp [wideLeft]⟩⟩
  · exact ⟨by simp, wideLeft i, Or.inl ⟨i, Or.inl rfl⟩,
      ⟨true, by simp [wideLeft]⟩, ⟨true, by simp [wideLeft]⟩⟩
  · exact ⟨by simp, wideLeft i, Or.inl ⟨i, Or.inl rfl⟩,
      ⟨true, by simp [wideLeft]⟩, ⟨true, by simp [wideLeft]⟩⟩
  · exact ⟨by simp, wideRight i, Or.inl ⟨i, Or.inr rfl⟩,
      ⟨false, by simp [wideRight]⟩, ⟨true, by simp [wideRight]⟩⟩
  · exact ⟨by simp, wideRight i, Or.inl ⟨i, Or.inr rfl⟩,
      ⟨false, by simp [wideRight]⟩, ⟨true, by simp [wideRight]⟩⟩
  · exact ⟨by simp, wideRight i, Or.inl ⟨i, Or.inr rfl⟩,
      ⟨false, by simp [wideRight]⟩, ⟨true, by simp [wideRight]⟩⟩

theorem adjacent_next_centers {t n : ℕ} (hn : n + 1 < t) :
    adjacent (⟨n, by omega⟩, 0) (⟨n + 1, hn⟩, 0) := by
  refine ⟨?_, linkLeft ⟨n, by omega⟩ ⟨n + 1, hn⟩,
    Or.inr ⟨n, hn, Or.inl rfl⟩, ⟨false, ?_⟩, ⟨true, ?_⟩⟩
  · intro heq
    have hval := congrArg (fun p : Var t => p.1.val) heq
    simp at hval
  · simp [linkLeft]
  · simp [linkLeft]

theorem interaction_graph_connected {t : ℕ} (ht : 0 < t) (v : Var t) :
    Relation.ReflTransGen adjacent (⟨0, ht⟩, 0) v := by
  have center_path : ∀ n : ℕ, ∀ hn : n < t,
      Relation.ReflTransGen adjacent (⟨0, ht⟩, 0) (⟨n, hn⟩, 0) := by
    intro n
    induction n with
    | zero => intro hn; exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro hn
      have hprev : n < t := by omega
      exact Relation.ReflTransGen.tail (ih hprev) (adjacent_next_centers hn)
  have hcenter := center_path v.1.val v.1.isLt
  by_cases hv : v.2 = 0
  · cases v with
    | mk i k => cases hv; exact hcenter
  · exact Relation.ReflTransGen.tail hcenter (adjacent_center_private v.1 v.2 hv)

theorem chain_and_unequal_unsatisfiable {t : ℕ} (ht : 0 < t)
    (ρ : Assignment t) (hchain : chainEqual ρ)
    (hneq : unequalClauses ρ ⟨0, ht⟩ ⟨t - 1, by omega⟩) : False := by
  have heq := chain_centers_equal ht ρ hchain ⟨t - 1, by omega⟩
  exact ((unequalClauses_iff ρ _ _).mp hneq) heq.symm

theorem satisfiable_base (t : ℕ) : ∃ ρ : Assignment t, formulaSat ρ :=
  ⟨canonical, (formulaSat_iff canonical).mpr canonical_satisfies⟩

theorem unsatisfiable_unequal (t : ℕ) (ht : 0 < t) :
    ¬ ∃ ρ : Assignment t, unequalFormulaSat ht ρ := by
  rintro ⟨ρ, hbase, hneq⟩
  exact chain_and_unequal_unsatisfiable ht ρ ((formulaSat_iff ρ).mp hbase).2 hneq

theorem fixed_exact (t : ℕ) :
    (∃ q : Assignment t, globalStrong q ∧ globalCost q = 3 * t) ∧
    (∀ q : Assignment t, globalStrong q → 3 * t ≤ globalCost q) := by
  constructor
  · obtain ⟨s, hs, hsize⟩ := (P06B_IndependentGadgetExactStrongSet t).1
    refine ⟨fromFamily s, ?_, ?_⟩
    · apply (globalStrong_iff_blocks (fromFamily s)).mpr
      simpa using hs
    · simpa [globalCost] using hsize
  · intro q h
    exact (P06B_IndependentGadgetExactStrongSet t).2 (localSelected q)
      ((globalStrong_iff_blocks q).mp h)

theorem adaptive_exact (t : ℕ) :
    (∀ ρ : Assignment t,
      satGood (globalStrategy ρ) ρ ∧ globalCost (globalStrategy ρ) = 2 * t) ∧
    (∀ (q ρ : Assignment t), satGood q ρ → 2 * t ≤ globalCost q) := by
  constructor
  · intro ρ
    have h := (P06B_IndependentAdaptiveExactCost t).1 (localAssignment ρ)
    constructor
    · apply (satGood_iff_wide (globalStrategy ρ) ρ).mpr
      apply (globalWideGood_iff_blocks (globalStrategy ρ) ρ).mpr
      simpa [globalStrategy] using h.1
    · simpa [globalCost, globalStrategy] using h.2
  · intro q ρ h
    apply (P06B_IndependentAdaptiveExactCost t).2 (localSelected q) (localAssignment ρ)
    exact (globalWideGood_iff_blocks q ρ).mp ((satGood_iff_wide q ρ).mp h)


theorem globalUnsatStrong_iff {t : ℕ} (ht : 0 < t) (q : Assignment t) :
    globalUnsatStrong ht q ↔ globalStrong q := by
  simp [globalUnsatStrong, globalStrong, unsatGood_iff_sat]

theorem fixed_unsat_exact (t : ℕ) (ht : 0 < t) :
    (∃ q : Assignment t, globalUnsatStrong ht q ∧ globalCost q = 3 * t) ∧
    (∀ q : Assignment t, globalUnsatStrong ht q → 3 * t ≤ globalCost q) := by
  simpa [globalUnsatStrong_iff] using fixed_exact t

theorem adaptive_unsat_exact (t : ℕ) (ht : 0 < t) :
    (∀ ρ : Assignment t,
      unsatGood ht (globalStrategy ρ) ρ ∧ globalCost (globalStrategy ρ) = 2 * t) ∧
    (∀ (q ρ : Assignment t), unsatGood ht q ρ → 2 * t ≤ globalCost q) := by
  simpa [unsatGood_iff_sat] using adaptive_exact t


def blockPlan {t : ℕ} : List (Fin t) → QueryTree t
  | [] => .leaf
  | i :: rest =>
      let next := blockPlan rest
      .query (i, 0) (.query (i, 1) next next) (.query (i, 4) next next)

theorem blockPlan_depth {t : ℕ} (l : List (Fin t)) :
    treeDepth (blockPlan l) = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons i rest ih =>
      simp [blockPlan, treeDepth, ih, Nat.mul_succ]
      omega

theorem blockPlan_path {t : ℕ} (l : List (Fin t)) (ρ : Assignment t)
    (i : Fin t) (v : Fin 7) :
    (i, v) ∈ pathQueries ρ (blockPlan l) ↔
      i ∈ l ∧ P06BAdaptiveRelease.firstStrategy (ρ (i, 0)) v = true := by
  induction l with
  | nil => simp [blockPlan, pathQueries]
  | cons j rest ih =>
      by_cases hij : i = j
      · subst i
        cases h : ρ (j, 0) <;>
          simp [blockPlan, pathQueries, h, ih, P06BAdaptiveRelease.firstStrategy] <;> tauto
      · cases h : ρ (j, 0) <;>
          simp [blockPlan, pathQueries, h, ih, P06BAdaptiveRelease.firstStrategy, hij]

noncomputable def planTree (t : ℕ) : QueryTree t :=
  blockPlan (Finset.univ : Finset (Fin t)).toList

theorem planTree_depth (t : ℕ) : treeDepth (planTree t) = 2 * t := by
  simp [planTree, blockPlan_depth]

theorem planTree_path {t : ℕ} (ρ : Assignment t) (v : Var t) :
    v ∈ pathQueries ρ (planTree t) ↔ globalStrategy ρ v = true := by
  cases v with
  | mk i v =>
    simpa [planTree, globalStrategy, fromFamily, localAssignment,
      P06BAdaptiveRelease.familyStrategy] using blockPlan_path
        (Finset.univ : Finset (Fin t)).toList ρ i v


theorem planTree_selection {t : ℕ} (ρ : Assignment t) :
    pathSelection ρ (planTree t) = globalStrategy ρ := by
  funext v
  cases hv : globalStrategy ρ v <;> simp [pathSelection, planTree_path, hv]

theorem pathQueries_card_le_depth {t : ℕ} (ρ : Assignment t) (tree : QueryTree t) :
    (pathQueries ρ tree).card ≤ treeDepth tree := by
  induction tree with
  | leaf => simp [pathQueries, treeDepth]
  | query v lo hi hlo hhi =>
    cases h : ρ v
    · simp only [pathQueries, h, Bool.false_eq_true, ↓reduceIte, treeDepth]
      have hmax := Nat.le_max_left (treeDepth lo) (treeDepth hi)
      have hins := Finset.card_insert_le v (pathQueries ρ lo)
      omega
    · simp only [pathQueries, h, ↓reduceIte, treeDepth]
      have hmax := Nat.le_max_right (treeDepth lo) (treeDepth hi)
      have hins := Finset.card_insert_le v (pathQueries ρ hi)
      omega

theorem globalCost_eq_card {t : ℕ} (q : Assignment t) :
    globalCost q = ((Finset.univ : Finset (Var t)).filter fun v => q v = true).card := by
  let chosen := (Finset.univ : Finset (Var t)).filter fun v => q v = true
  have hfiber (i : Fin t) :
      P06BFixed.selectedSize (localSelected q i) =
        (chosen.filter fun v => v.1 = i).card := by
    unfold P06BFixed.selectedSize localSelected
    apply Finset.card_bij (fun v _ => (i, v))
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_filter.mpr ⟨by simpa [chosen] using hv, rfl⟩
    · intro a ha b hb hab
      exact congrArg Prod.snd hab
    · intro v hv
      rcases v with ⟨j, w⟩
      have ⟨hchosen, heq⟩ := Finset.mem_filter.mp hv
      dsimp at heq
      subst j
      refine ⟨w, ?_, rfl⟩
      simpa [chosen] using hchosen
  unfold globalCost P06BFixed.familySize
  simp_rw [hfiber]
  simpa [chosen] using (Finset.sum_card_fiberwise_eq_card_filter chosen
    (Finset.univ : Finset (Fin t)) Prod.fst)

theorem selection_cost_eq_path_card {t : ℕ} (ρ : Assignment t) (tree : QueryTree t) :
    globalCost (pathSelection ρ tree) = (pathQueries ρ tree).card := by
  rw [globalCost_eq_card]
  simp [pathSelection]

theorem planTree_correct {t : ℕ} (ρ : Assignment t) :
    satGood (pathSelection ρ (planTree t)) ρ := by
  rw [planTree_selection]
  exact ((adaptive_exact t).1 ρ).1

theorem any_correct_tree_depth {t : ℕ} (tree : QueryTree t)
    (h : ∀ ρ, satGood (pathSelection ρ tree) ρ) :
    2 * t ≤ treeDepth tree := by
  let ρ : Assignment t := fun _ => false
  have hcost := (adaptive_exact t).2 (pathSelection ρ tree) ρ (h ρ)
  rw [selection_cost_eq_path_card] at hcost
  exact hcost.trans (pathQueries_card_le_depth ρ tree)

theorem exact_tree_depth (t : ℕ) :
    (∃ tree : QueryTree t, treeDepth tree = 2 * t ∧
      ∀ ρ, satGood (pathSelection ρ tree) ρ) ∧
    (∀ tree : QueryTree t, (∀ ρ, satGood (pathSelection ρ tree) ρ) →
      2 * t ≤ treeDepth tree) := by
  exact ⟨⟨planTree t, planTree_depth t, planTree_correct⟩, any_correct_tree_depth⟩

theorem exact_unsat_tree_depth (t : ℕ) (ht : 0 < t) :
    (∃ tree : QueryTree t, treeDepth tree = 2 * t ∧
      ∀ ρ, unsatGood ht (pathSelection ρ tree) ρ) ∧
    (∀ tree : QueryTree t, (∀ ρ, unsatGood ht (pathSelection ρ tree) ρ) →
      2 * t ≤ treeDepth tree) := by
  simpa [unsatGood_iff_sat] using exact_tree_depth t


theorem complete_connected_separation (t : ℕ) (ht : 0 < t) : FullResult t ht := by
  exact ⟨satisfiable_base t, unsatisfiable_unequal t ht, interaction_graph_connected ht,
    every_center_assignment_extends, base_clauses_width_four, globalCost_eq_card,
    fixed_exact t, fixed_unsat_exact t ht, exact_tree_depth t, exact_unsat_tree_depth t ht⟩


end P06BConnected

theorem solution (t : ℕ) (ht : 2 ≤ t) :
    P06BConnected.FullResult t (by omega) := by
  exact P06BConnected.complete_connected_separation t (by omega)

#print axioms solution
