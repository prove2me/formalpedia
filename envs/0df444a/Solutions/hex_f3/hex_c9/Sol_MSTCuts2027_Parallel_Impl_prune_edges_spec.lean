-- Prove2me | solution 1 for MSTCuts2027.Parallel.Impl.prune_edges_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:17:08.962519+00:00
-- url     : https://prove2.me/submissions/df4dc07d-5c2b-4f67-a5f4-bc8270ad072a

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
import Theorems.hex_e5.hex_11.Thm_MSTCuts2027_Parallel_Impl_prune_one_spec

open MSTCuts2027.Parallel Prog

/-- The locations a `pPruneOne` run for `x` may write. -/
private def WLoc (n x lb : ℕ) (ℓ : Loc) : Prop :=
  ℓ ∈ treeCells n x lb ∨ ℓ = Loc.word (roundsAddr n x lb)

private theorem wform {n x lb : ℕ} (hx : x < n) (hl : lb < n) {ℓ : Loc} (h : WLoc n x lb ℓ) :
    ∃ a, ℓ = Loc.word a ∧ ((treeBase n ≤ a ∧ a < cutBase n) ∨ roundsBase n ≤ a) := by
  rcases h with ⟨j, hj, i, hi, rfl⟩ | rfl
  · exact ⟨_, rfl, Or.inl ⟨treeAddr_ge _ _ _ _, treeAddr_lt hx hl hj hi⟩⟩
  · exact ⟨_, rfl, Or.inr (roundsAddr_ge _ _)⟩

private theorem wsep {n x x' lb : ℕ} (hx : x < n) (hx' : x' < n) (hl : lb < n) (hne : x ≠ x')
    {ℓ : Loc} (h : WLoc n x lb ℓ) (h' : WLoc n x' lb ℓ) : False := by
  have hcr := cutBase_le_roundsBase (n := n)
  rcases h with ⟨j, hj, i, hi, rfl⟩ | rfl <;> rcases h' with ⟨j', hj', i', hi', h2⟩ | h2
  · simp only [Loc.word.injEq] at h2
    exact hne (treeAddr_inj hl hj hi hl hj' hi' h2).1
  · simp only [Loc.word.injEq] at h2
    have := treeAddr_lt hx hl hj hi; have := roundsAddr_ge (n := n) x' lb; omega
  · simp only [Loc.word.injEq] at h2
    have := treeAddr_lt hx' hl hj' hi'; have := roundsAddr_ge (n := n) x lb; omega
  · simp only [Loc.word.injEq] at h2
    exact hne (roundsAddr_inj hl hl h2).1

private theorem rsep {n x lb : ℕ} (hx : x < n) (hl : lb < n) {mem : ℕ → ℤ} {B : Finset (Fin n)}
    (hptr : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ∃ p : ℕ, mem (tableAddr n u v) = (p : ℤ) ∧
      cutBase n ≤ p ∧ p + n ≤ roundsBase n)
    {ℓ : Loc} (h : WLoc n x lb ℓ)
    (h' : ℓ ∈ SharedLoc n ∨ ℓ ∈ tableCells n B B ∨ ℓ ∈ ptrCells n mem B) : False := by
  obtain ⟨a, rfl, ha⟩ := wform hx hl h
  have h1 := table_lt_treeBase (n := n)
  have h2 := treeBase_le_cutBase (n := n)
  have h3 := cutBase_le_roundsBase (n := n)
  rcases h' with (h0 | ⟨i, hi, hia⟩) | ⟨u, -, v, -, hab⟩ | ⟨u, hu, v, hv, huv, w, hw, hab⟩
  · simp only [Loc.word.injEq] at h0; subst h0; omega
  · simp only [Loc.word.injEq] at hia; subst hia
    have := ordAddr_lt (n := n) hi; omega
  · simp only [Loc.word.injEq] at hab; subst hab
    have := tableAddr_lt u.2 v.2; omega
  · simp only [Loc.word.injEq] at hab; subst hab
    obtain ⟨p, hp, hp1, hp2⟩ := hptr u hu v hv huv
    rw [hp, Int.toNat_natCast] at ha
    omega

theorem solution : ∃ c : ℕ, ∀ (n : ℕ) (P : Oracle ℝ n) (σ : Store ℝ) (la lb : ℕ)
    (LA LB : List (Fin n)),
    IsReady n σ → LB ≠ [] → OrdOK σ la LA → OrdOK σ lb LB → Disjoint LA.toFinset LB.toFinset →
    (∀ u ∈ LB, ∀ v ∈ LB, u ≠ v → ∃ p : ℕ, σ.mem (tableAddr n u v) = (p : ℤ) ∧
      cutBase n ≤ p ∧ p + n ≤ roundsBase n) →
    ∃ o, Halts (machine P) algorithms Prog.pPruneEdges
        [(la : ℤ), (LA.length : ℤ), (lb : ℤ), (LB.length : ℤ)] σ o ∧
      (∀ x ∈ LA, IsRecursionTree o.store.mem x lb LB ∧
        o.store.mem (roundsAddr n x lb) = (Nat.clog 2 LB.length : ℤ)) ∧
      (∀ ℓ ∈ o.writes, ∃ x ∈ LA, ℓ ∈ treeCells n x lb ∨ ℓ = Loc.word (roundsAddr n x lb)) ∧
      (∀ ℓ ∈ o.reads, ℓ ∈ SharedLoc n ∨ (∃ x ∈ LA, ℓ ∈ treeCells n x lb) ∨
        ℓ ∈ tableCells n LB.toFinset LB.toFinset ∨ ℓ ∈ ptrCells n σ.mem LB.toFinset) ∧
      o.work ≤ c * (LA.length * LB.length + 1) ∧ o.depth ≤ c * (Nat.clog 2 LB.length + 1) := by
  obtain ⟨c1, h1⟩ := Impl.prune_one_spec
  refine ⟨c1 + 2, ?_⟩
  intro n P σ la lb LA LB hσ hLB hA hB hdis hptr
  have hBlen : 1 ≤ LB.length := List.length_pos_iff.2 hLB
  have hlbn : lb < n := by have := hB.2.1; omega
  have hlaA : la + LA.length ≤ n := hA.2.1
  have hBn : lb + LB.length ≤ n := hB.2.1
  have hptr' : ∀ u ∈ LB.toFinset, ∀ v ∈ LB.toFinset, u ≠ v → ∃ p : ℕ,
      σ.mem (tableAddr n u v) = (p : ℤ) ∧ cutBase n ≤ p ∧ p + n ≤ roundsBase n :=
    fun u hu v hv huv => hptr u (List.mem_toFinset.1 hu) v (List.mem_toFinset.1 hv) huv
  have hW : (n + 2) ^ 6 ≤ (machine P).wordMax := le_refl _
  have hTB : treeBase n ≤ (machine P).wordMax := by
    calc treeBase n ≤ (n + 2) ^ 2 := by unfold treeBase; nlinarith
      _ ≤ (n + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ = (machine P).wordMax := rfl
  have hnW : n ≤ (machine P).wordMax := by unfold treeBase at hTB; nlinarith
  set m := LA.length with hm
  set sb := LB.length with hsb
  set vars : ℕ → ℤ := frame [(la : ℤ), (m : ℤ), (lb : ℤ), (sb : ℤ)] with hvars
  -- the property of thread `k`
  let TP : (k : ℕ) → k < m → Outcome ℝ → Prop := fun k hk o =>
    IsRecursionTree o.store.mem LA[k] lb LB ∧
    o.store.mem (roundsAddr n LA[k] lb) = (Nat.clog 2 sb : ℤ) ∧
    (∀ ℓ ∈ o.writes, WLoc n LA[k] lb ℓ) ∧
    (∀ ℓ ∈ o.reads, ℓ ∈ SharedLoc n ∨ ℓ ∈ treeCells n LA[k] lb ∨
      ℓ ∈ tableCells n LB.toFinset LB.toFinset ∨ ℓ ∈ ptrCells n σ.mem LB.toFinset) ∧
    o.work ≤ c1 * sb + 1 ∧ o.depth ≤ c1 * (Nat.clog 2 sb + 1) + 1
  have hthread : ∀ k (hk : k < m), Spec (machine P) algorithms
      (.call pPruneOne [.read (eOrd (.var 0 + .var 4)), .var 2, .var 3]) σ
      (Function.update vars 4 (((0 : ℕ) : ℤ) + (k : ℤ))) (TP k hk) := by
    intro k hk
    set vk := Function.update vars 4 (((0 : ℕ) : ℤ) + (k : ℤ)) with hvk
    let S : Finset Loc := {Loc.word 0, Loc.word (ordAddr n (la + k))}
    have e0 : EvalTo (machine P) σ vk (.var 0) (la : ℤ) S :=
      evalTo_natVar (by simp [vk, vars, frame]) (by omega)
    have e4 : EvalTo (machine P) σ vk (.var 4) (k : ℤ) S :=
      evalTo_natVar (by simp [vk]) (by omega)
    have e04 := evalTo_natAdd e0 e4 (by omega)
    have eord := evalTo_eOrd (S := S) hσ.1 (by simp [S]) hW e04 (by omega)
    have hxk := (LA[k]).2
    have ex := evalTo_natRead eord (le_trans (le_of_lt (ordAddr_lt (n := n) (i := la + k)
      (by omega))) hTB) (by simp [S]) (hA.2.2 k hk) (by omega)
    have e2 : EvalTo (machine P) σ vk (.var 2) (lb : ℤ) S :=
      evalTo_natVar (by simp [vk, vars, frame]) (by omega)
    have e3 : EvalTo (machine P) σ vk (.var 3) (sb : ℤ) S :=
      evalTo_natVar (by simp [vk, vars, frame]) (by omega)
    have hl := evalListTo_cons ex (evalListTo_cons e2 (evalListTo_cons e3 evalListTo_nil))
    have hxB : LA[k] ∉ LB := by
      intro h
      exact Finset.disjoint_left.1 hdis (List.mem_toFinset.2 (List.getElem_mem hk))
        (List.mem_toFinset.2 h)
    refine spec_call_halts hl (h1 n P σ LA[k] lb LB hσ hLB hB hxB hptr) ?_
    intro o ho r hrS
    obtain ⟨htree, hr, hw, hrd, hwk, hdp⟩ := ho
    refine ⟨htree, hr, hw, ?_, by simp only [hsb]; omega, by simp only [hsb]; omega⟩
    intro ℓ hℓ
    rcases Finset.mem_union.1 hℓ with hℓ | hℓ
    · have := hrS hℓ
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at this
      left
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨la + k, by omega, rfl⟩
    · exact hrd ℓ hℓ
  -- choose the thread outcomes
  have hex : ∀ k, ∃ o, ∀ hk : k < m, Runs (machine P) algorithms
      (.call pPruneOne [.read (eOrd (.var 0 + .var 4)), .var 2, .var 3]) σ
      (Function.update vars 4 (((0 : ℕ) : ℤ) + (k : ℤ))) o ∧ TP k hk o := by
    intro k
    by_cases hk : k < m
    · obtain ⟨o, h1, h2⟩ := hthread k hk; exact ⟨o, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨⟨σ, vars, ∅, ∅, 0, 0⟩, fun h => absurd h hk⟩
  choose g hg using hex
  set outs := (List.range m).map g with houts
  have hmem : ∀ k (hk : k < m), g k ∈ outs := fun k hk =>
    List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
  have hmem' : ∀ o ∈ outs, ∃ k, ∃ hk : k < m, o = g k := by
    intro o ho
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ho
    exact ⟨k, List.mem_range.1 hk, rfl⟩
  have hxn : ∀ k (hk : k < m), (LA[k] : ℕ) < n := fun k hk => (LA[k]).2
  have hxne : ∀ k (hk : k < m) k' (hk' : k' < m), k ≠ k' → (LA[k] : ℕ) ≠ (LA[k'] : ℕ) := by
    intro k hk k' hk' hne h
    exact hne ((hA.1.getElem_inj_iff).1 (Fin.ext h))
  -- compatibility
  have hcompat : ∀ k (hk : k < m) k' (hk' : k' < m), k ≠ k' → Compatible (g k) (g k') := by
    intro k hk k' hk' hne
    obtain ⟨-, -, hw, hr, -, -⟩ := (hg k hk).2
    obtain ⟨-, -, hw', hr', -, -⟩ := (hg k' hk').2
    have sep1 : ∀ ℓ, ℓ ∈ (g k).writes → ℓ ∈ (g k').reads → False := by
      intro ℓ h h'
      rcases hr' ℓ h' with h2 | h2 | h2 | h2
      · exact rsep (hxn k hk) hlbn hptr' (hw ℓ h) (Or.inl h2)
      · exact wsep (hxn k hk) (hxn k' hk') hlbn (hxne k hk k' hk' hne) (hw ℓ h) (Or.inl h2)
      · exact rsep (hxn k hk) hlbn hptr' (hw ℓ h) (Or.inr (Or.inl h2))
      · exact rsep (hxn k hk) hlbn hptr' (hw ℓ h) (Or.inr (Or.inr h2))
    have sep2 : ∀ ℓ, ℓ ∈ (g k).reads → ℓ ∈ (g k').writes → False := by
      intro ℓ h' h
      rcases hr ℓ h' with h2 | h2 | h2 | h2
      · exact rsep (hxn k' hk') hlbn hptr' (hw' ℓ h) (Or.inl h2)
      · exact wsep (hxn k' hk') (hxn k hk) hlbn (hxne k' hk' k hk (Ne.symm hne)) (hw' ℓ h)
          (Or.inl h2)
      · exact rsep (hxn k' hk') hlbn hptr' (hw' ℓ h) (Or.inr (Or.inl h2))
      · exact rsep (hxn k' hk') hlbn hptr' (hw' ℓ h) (Or.inr (Or.inr h2))
    refine ⟨Finset.disjoint_left.2 fun _ h h' => ?_,
      Finset.disjoint_left.2 fun _ h h' => sep1 _ h h',
      Finset.disjoint_left.2 fun _ h h' => sep2 _ h h'⟩
    exact wsep (hxn k hk) (hxn k' hk') hlbn (hxne k hk k' hk' hne) (hw _ h) (hw' _ h')
  have hc : outs.Pairwise Compatible := by
    rw [houts, List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun ha hb hab => ?_
    exact hcompat _ (List.mem_range.1 ha) _ (List.mem_range.1 hb) (Nat.ne_of_lt hab)
  have hdisj := compatible_pairwise_disjoint hc
  -- the merged memory agrees with a thread on locations no other thread writes
  have hmerge : ∀ k (hk : k < m) (a : ℕ), (∀ k' (hk' : k' < m), k' ≠ k →
      Loc.word a ∉ (g k').writes) → (parStore σ outs).mem a = (g k).store.mem a := by
    intro k hk a ha
    by_cases hw : Loc.word a ∈ (g k).writes
    · exact parStore_mem_of a outs σ hdisj (g k) (hmem k hk) hw
    · rw [parStore_mem_not a outs σ ?_, ((hg k hk).1.frame_mem hw)]
      intro o ho
      obtain ⟨k', hk', rfl⟩ := hmem' o ho
      by_cases hkk : k' = k
      · subst hkk; exact hw
      · exact ha k' hk' hkk
  -- now run the loop
  apply spec_of_halts (body := pruneEdgesBody) rfl
  have hlo : EvalTo (machine P) σ vars (.const ((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) ∅ :=
    evalTo_natConst 0 (Nat.zero_le _)
  have hhi : EvalTo (machine P) σ vars (.var 1) (m : ℤ) ∅ :=
    evalTo_natVar (by simp [vars, frame]) (by omega)
  have hmm : ((m : ℤ) - ((0 : ℕ) : ℤ)).toNat = m := by simp
  refine spec_parFor (i := 4) hlo hhi g ?_ ?_ ?_
  · rw [hmm]; intro k hk; exact (hg k hk).1
  · rw [hmm]; exact hc
  · rw [hmm]
    intro r hr
    have hr0 : r = ∅ := Finset.subset_empty.1 hr
    subst hr0
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
      obtain ⟨htree, hrd, hw, -, -, -⟩ := (hg k hk).2
      have hnotw : ∀ a, (treeBase n ≤ a ∧ a < cutBase n ∨ roundsBase n ≤ a) →
          ¬ (Loc.word a ∈ treeCells n LA[k] lb) → ¬ (a < 1 + n * n) →
          ¬ (cutBase n ≤ a ∧ a < roundsBase n) → True := fun _ _ _ _ _ => trivial
      clear hnotw
      have hother : ∀ a, (Loc.word a ∈ treeCells n LA[k] lb ∨ (1 ≤ a ∧ a < 1 + n * n) ∨
          (cutBase n ≤ a ∧ a < roundsBase n)) →
          ∀ k' (hk' : k' < m), k' ≠ k → Loc.word a ∉ (g k').writes := by
        intro a ha k' hk' hne hw'
        have hW' := (hg k' hk').2.2.2.1 _ hw'
        rcases ha with ha | ha | ha
        · exact wsep (hxn k' hk') (hxn k hk) hlbn (hxne k' hk' k hk hne) hW' (Or.inl ha)
        · obtain ⟨b, hb, hb'⟩ := wform (hxn k' hk') hlbn hW'
          simp only [Loc.word.injEq] at hb; subst hb
          have := table_lt_treeBase (n := n); have := treeBase_le_cutBase (n := n)
          have := cutBase_le_roundsBase (n := n); omega
        · obtain ⟨b, hb, hb'⟩ := wform (hxn k' hk') hlbn hW'
          simp only [Loc.word.injEq] at hb; subst hb
          omega
      refine ⟨?_, ?_⟩
      · unfold IsRecursionTree at htree ⊢
        refine TreeUpTo.congr htree le_rfl hB.1 hBn ?_ ?_
        · intro u hu v hv huv
          obtain ⟨p, hp, hp1, hp2⟩ := hptr u hu v hv huv
          refine ⟨p, ?_, hp1, hp2⟩
          rw [(hg k hk).1.frame_mem]
          · exact hp
          · intro hw2
            obtain ⟨b, hb, hb'⟩ := wform (hxn k hk) hlbn (hw _ hw2)
            simp only [Loc.word.injEq] at hb
            have := tableAddr_lt u.2 v.2; have := table_lt_treeBase (n := n)
            have := treeBase_le_cutBase (n := n); have := cutBase_le_roundsBase (n := n)
            omega
        · intro a ha
          exact hmerge k hk a (hother a ha)
      · show (parStore σ outs).mem _ = _
        rw [hmerge k hk _ ?_]
        · exact hrd
        · intro k' hk' hne hw'
          exact wsep (hxn k' hk') (hxn k hk) hlbn (hxne k' hk' k hk hne)
            ((hg k' hk').2.2.2.1 _ hw') (Or.inr rfl)
    · intro ℓ hℓ
      simp only [parOutcome] at hℓ
      rcases (mem_foldl_union _ ℓ outs ∅).1 hℓ with h | ⟨o, ho, h⟩
      · simp at h
      · obtain ⟨k, hk, rfl⟩ := hmem' o ho
        exact ⟨LA[k], List.getElem_mem hk, (hg k hk).2.2.2.1 ℓ h⟩
    · intro ℓ hℓ
      simp only [parOutcome] at hℓ
      rcases (mem_foldl_union _ ℓ outs ∅).1 hℓ with h | ⟨o, ho, h⟩
      · simp at h
      · obtain ⟨k, hk, rfl⟩ := hmem' o ho
        rcases (hg k hk).2.2.2.2.1 ℓ h with h2 | h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl ⟨LA[k], List.getElem_mem hk, h2⟩)
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr h2))
    · simp only [parOutcome]
      have hs : (outs.map Outcome.work).sum ≤ (outs.map Outcome.work).length • (c1 * sb + 1) := by
        apply List.sum_le_card_nsmul
        intro w hw
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hw
        obtain ⟨k, hk, rfl⟩ := hmem' o ho
        exact (hg k hk).2.2.2.2.2.1
      have hlen : (outs.map Outcome.work).length = m := by simp [outs]
      rw [hlen, smul_eq_mul] at hs
      have : m ≤ m * sb := Nat.le_mul_of_pos_right m hBlen
      nlinarith
    · simp only [parOutcome]
      have hd : (outs.map Outcome.depth).foldr max 0 ≤ c1 * (Nat.clog 2 sb + 1) + 1 := by
        apply foldr_max_le
        intro d hd
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hd
        obtain ⟨k, hk, rfl⟩ := hmem' o ho
        exact (hg k hk).2.2.2.2.2.2
      nlinarith
