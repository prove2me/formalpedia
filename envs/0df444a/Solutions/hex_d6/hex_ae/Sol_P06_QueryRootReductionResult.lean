-- Prove2me | solution 1 for P06_QueryRootReductionResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T12:39:42.031689+00:00
-- url     : https://prove2.me/submissions/11d55676-a8b8-4f3e-835f-dd76b32291d2

import Definitions.hex_df.hex_c1.Def_P06_QueryRootReductionModel

namespace QueryDAG.ExplicitReductionDAG
open QueryDAG.FiniteGridChecker

theorem chosenVariables_eq_of_agree (w x : Nat) (a a₀ : Nat → Bool)
    (hagrees : ∀ i, i < x → a i = a₀ i) :
    chosenVariables w x a = chosenVariables w x a₀ := by
  unfold chosenVariables
  congr 1
  apply Finset.image_congr
  intro i hi
  simp only [Finset.mem_coe, Finset.mem_range] at hi
  change mainMarker w i (!a i) = mainMarker w i (!a₀ i)
  rw [hagrees i hi]

theorem selected_root_poison_iff_satisfyingExtension
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) (hxw : x ≤ w)
    (a₀ : Nat → Bool)
    (hvars : ∀ clause, clause ∈ cnf → ∀ lit, lit ∈ clause → lit.1 < w) :
    (∃ trace, Run cnf w x hw hx (.selectW ⟨0, hw⟩) trace .poison ∧
      ∀ v ∈ chosenVariables w x a₀, ¬ Conflict trace v) ↔
    ∃ a : Nat → Bool, cnfSatisfied a cnf = true ∧
      ∀ i, i < x → a i = a₀ i := by
  constructor
  · rintro ⟨trace, hrun, hfree⟩
    exact selected_root_poison_soundness cnf w x hw hx hxw a₀ hvars trace hrun hfree
  · rintro ⟨a, hsat, hagrees⟩
    obtain ⟨trace, hrun, hfree⟩ :=
      satisfyingAssignment_gives_selectedConflictFree_rootRun
        a cnf w x hw hx hxw hvars hsat
    have heq := chosenVariables_eq_of_agree w x a a₀ hagrees
    exact ⟨trace, hrun, by simpa [heq] using hfree⟩

theorem chosen_strongBlock_iff_no_satisfyingExtension
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) (hxw : x ≤ w)
    (a₀ : Nat → Bool)
    (hvars : ∀ clause, clause ∈ cnf → ∀ lit, lit ∈ clause → lit.1 < w) :
    StronglyBlocksPoison cnf w x hw hx (chosenVariables w x a₀) ↔
      ∀ a : Nat → Bool, (∀ i, i < x → a i = a₀ i) →
        cnfSatisfied a cnf = false := by
  classical
  constructor
  · intro hblock a hagrees
    cases hsat : cnfSatisfied a cnf with
    | false => rfl
    | true =>
        obtain ⟨trace, hrun, hfree⟩ :=
          (selected_root_poison_iff_satisfyingExtension
            cnf w x hw hx hxw a₀ hvars).2 ⟨a, hsat, hagrees⟩
        obtain ⟨v, hv, hconf⟩ := hblock trace hrun
        exact False.elim (hfree v hv hconf)
  · intro hnone trace hrun
    by_contra hnot
    have hfree : ∀ v ∈ chosenVariables w x a₀, ¬ Conflict trace v := by
      intro v hv hc
      exact hnot ⟨v, hv, hc⟩
    obtain ⟨a, hsat, hagrees⟩ :=
      (selected_root_poison_iff_satisfyingExtension
        cnf w x hw hx hxw a₀ hvars).1 ⟨trace, hrun, hfree⟩
    have hfalse := hnone a hagrees
    rw [hsat] at hfalse
    cases hfalse

end QueryDAG.ExplicitReductionDAG

open QueryDAG.FiniteGridChecker
open QueryDAG.ExplicitReductionDAG

theorem solution
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) (hxw : x ≤ w)
    (hvars : ∀ clause, clause ∈ cnf → ∀ lit, lit ∈ clause → lit.1 < w) :
    ((∃ selected : Finset Nat, selected.card ≤ w + x ∧
      StronglyBlocksPoison cnf w x hw hx selected) ↔
      ∃ ex : Fin x → Bool, ∀ univ : Fin (w - x) → Bool,
        cnfSatisfied (mergeFiniteAssignments w x hxw ex univ) cnf = false) ∧
    (∀ trace, Run cnf w x hw hx (.selectW ⟨0, hw⟩) trace .poison →
      ∃ v, Conflict trace v) ∧
    (∀ n v b, query cnf w x n = some v →
      acyclicRank cnf w x hw hx (next cnf w x hw hx n b) <
        acyclicRank cnf w x hw hx n) ∧
    Fintype.card (Graph cnf w x) ≤

      3 * w + 10 * x + (cnf.length + 1) * (maxWidth cnf + 1) + 4 ∧
    (∀ n v, query cnf w x n = some v → v < 2 * w + 3 * x + 1) := by
  have hsemantic :
      (∃ selected : Finset Nat, selected.card ≤ w + x ∧
        StronglyBlocksPoison cnf w x hw hx selected) ↔
      ∃ a₀ : Nat → Bool, ∀ a : Nat → Bool,
        (∀ i, i < x → a i = a₀ i) → cnfSatisfied a cnf = false := by
    constructor
    · rintro ⟨selected, hbudget, hblock⟩
      let a₀ := selectedExistentialAssignment w selected
      have hshape := strongBlock_budget_forces_shape cnf w x hw hx selected hblock hbudget
      have hblockChosen : StronglyBlocksPoison cnf w x hw hx
          (chosenVariables w x a₀) := by
        change StronglyBlocksPoison cnf w x hw hx
          (chosenVariables w x (selectedExistentialAssignment w selected))
        rw [← hshape]
        exact hblock
      exact ⟨a₀, (chosen_strongBlock_iff_no_satisfyingExtension
        cnf w x hw hx hxw a₀ hvars).1 hblockChosen⟩
    · rintro ⟨a₀, hnone⟩
      refine ⟨chosenVariables w x a₀, ?_, ?_⟩
      · rw [chosenVariables_card]
      · exact (chosen_strongBlock_iff_no_satisfyingExtension
          cnf w x hw hx hxw a₀ hvars).2 hnone
  have hfinite :
      (∃ selected : Finset Nat, selected.card ≤ w + x ∧
        StronglyBlocksPoison cnf w x hw hx selected) ↔
      ∃ ex : Fin x → Bool, ∀ univ : Fin (w - x) → Bool,
        cnfSatisfied (mergeFiniteAssignments w x hxw ex univ) cnf = false := by
    rw [hsemantic]
    constructor
    · rintro ⟨a₀, hnone⟩
      let ex : Fin x → Bool := fun i => a₀ i.val
      refine ⟨ex, ?_⟩
      intro univ
      apply hnone (mergeFiniteAssignments w x hxw ex univ)
      intro i hi
      simp [mergeFiniteAssignments, hi, ex]
    · rintro ⟨ex, hnone⟩
      let a₀ := mergeFiniteAssignments w x hxw ex (fun _ => false)
      refine ⟨a₀, ?_⟩
      intro a hagrees
      let univ : Fin (w - x) → Bool := fun i => a (x + i.val)
      have hmerge : ∀ i, i < w →
          mergeFiniteAssignments w x hxw ex univ i = a i := by
        intro i hi
        by_cases hix : i < x
        · have ha := hagrees i hix
          simpa [mergeFiniteAssignments, hix, a₀] using ha.symm
        · have hxi : x ≤ i := by omega
          have hsum : x + (i - x) = i := Nat.add_sub_of_le hxi
          simp [mergeFiniteAssignments, hix, hi, univ, hsum]
      have heval := cnfSatisfied_congr_on_bounded
        (mergeFiniteAssignments w x hxw ex univ) a cnf w hvars hmerge
      rw [← heval]
      exact hnone univ
  have hroot : ∀ trace, Run cnf w x hw hx (.selectW ⟨0, hw⟩) trace .poison →
      ∃ v, Conflict trace v := by
    intro trace hrun
    rcases rootSelector_poison_decomp cnf w x hw hx ⟨0, hw⟩ trace hrun with
      hforce | hrest
    · obtain ⟨pre, i, tail, htrace, htail⟩ := hforce
      refine ⟨i.val, ?_⟩
      rw [htrace]
      exact conflict_append_right
        ((forceFirst_conflict_exact cnf w x hw hx i tail htail i.val).2 rfl)
    · rcases hrest with hpair | hmain
      · obtain ⟨pre, i, tail, htrace, htail⟩ := hpair
        refine ⟨markerZero w i.val, ?_⟩
        rw [htrace]
        exact conflict_append_right
          ((pairFirstZero_conflict_exact cnf w x hw hx i tail htail
            (markerZero w i.val)).2 (Or.inl rfl))
      · obtain ⟨pre, tail, htrace, htail⟩ := hmain
        obtain ⟨b, _, hconf⟩ :=
          mainX_poison_forces_its_marker_conflict cnf w x hw hx ⟨0, hx⟩ tail htail
        refine ⟨if b then markerOne w 0 else markerZero w 0, ?_⟩
        rw [htrace]
        exact conflict_append_right hconf
  exact ⟨hfinite, hroot,
    (fun n v b hq => query_next_rank_lt cnf w x hw hx n v b hq),
    graph_card_le cnf w x,
    fun n v hq => query_label_lt cnf w x hxw hvars n v hq⟩

#print axioms solution
