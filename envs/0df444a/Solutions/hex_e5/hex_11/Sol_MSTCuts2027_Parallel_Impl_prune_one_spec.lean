-- Prove2me | solution 1 for MSTCuts2027.Parallel.Impl.prune_one_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:16:56.119044+00:00
-- url     : https://prove2.me/submissions/df950e3a-b935-428a-8655-8b9ee27dc4de

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
import Theorems.hex_86.hex_f4.Thm_MSTCuts2027_Parallel_Impl_prune_loop_spec
open MSTCuts2027.Parallel Prog

namespace PLO

variable {n : ℕ}

private theorem roundsBase_le_W (P : Oracle ℝ n) : roundsBase n + n ≤ (machine P).wordMax := by
  apply pow6_bound
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  unfold roundsBase cutBase treeBase; nlinarith [hq]

private theorem spec_of_runs {M : Machine ℝ n} {Pg : Program} {s : Stmt} {σ : Store ℝ}
    {vars : ℕ → ℤ} {o : Outcome ℝ} {Q : Outcome ℝ → Prop} (h : Runs M Pg s σ vars o) (hq : Q o) :
    Spec M Pg s σ vars Q := ⟨o, h, hq⟩

private theorem spec_parFor0 {M : Machine ℝ n} {Pg : Program} {σ : Store ℝ} {vars : ℕ → ℤ}
    {S : Finset Loc} {Q : Outcome ℝ → Prop} {i : ℕ} {lo hi : Expr} {body : Stmt} {m : ℕ}
    (hlo : EvalTo M σ vars lo 0 S) (hhi : EvalTo M σ vars hi (m : ℤ) S) (g : ℕ → Outcome ℝ)
    (hg : ∀ k < m, Runs M Pg body σ (Function.update vars i (k : ℤ)) (g k))
    (hc : ((List.range m).map g).Pairwise Compatible)
    (h : ∀ r ⊆ S, Q (parOutcome σ vars r ((List.range m).map g))) :
    Spec M Pg (.parFor i lo hi body) σ vars Q := by
  have e : ((m : ℤ) - 0).toNat = m := by simp
  refine spec_parFor hlo hhi g (fun k hk => ?_) (by rw [e]; exact hc) (by rw [e]; exact h)
  rw [e] at hk; simpa using hg k hk

private theorem ready_of_runs {P : Oracle ℝ n} {s : Stmt} {σ : Store ℝ} {vars : ℕ → ℤ}
    {o : Outcome ℝ} (hσ : IsReady n σ) (h : Runs (machine P) algorithms s σ vars o)
    (h0 : Loc.word 0 ∉ o.writes) : IsReady n o.store := by
  refine ⟨by rw [h.frame_mem h0]; exact hσ.1, ?_⟩
  obtain ⟨fuel, hr⟩ := h
  have hW : 1 ≤ (machine P).wordMax := by
    show 1 ≤ wordBound n; unfold wordBound; exact Nat.one_le_pow _ _ (by omega)
  exact run_wordsOK hW fuel _ σ _ o hr hσ.2

/-- One thread of the leaf-copying `parFor`: `T(x)[0][i] := ord[l + i]`. -/
private theorem leaf_thread (P : Oracle ℝ n) (σ : Store ℝ) (x : Fin n) (l s i : ℕ)
    (hσ : IsReady n σ) (hli : l + i < n) :
    ∃ o, Runs (machine P) algorithms
      (.write (eTree (.var 0) (.var 1) 0 (.var 3)) (.read (eOrd (Expr.var 1 + .var 3)))) σ
        (Function.update (frame [((x : ℕ) : ℤ), (l : ℤ), (s : ℤ)]) 3 (i : ℤ)) o ∧
      o.store = { σ with mem := Function.update σ.mem (treeAddr n x l 0 i) (σ.mem (ordAddr n (l + i))) } ∧
      o.reads ⊆ {Loc.word 0, Loc.word (ordAddr n (l + i))} ∧
      o.writes = {Loc.word (treeAddr n x l 0 i)} ∧ o.work = 1 ∧ o.depth = 1 := by
  have hx := x.2
  have hrw := roundsBase_le_W P
  have hcr := cutBase_le_roundsBase (n := n)
  have htc := treeBase_le_cutBase (n := n)
  have htt := table_lt_treeBase (n := n)
  have hnW : n ≤ (machine P).wordMax := by omega
  set vars := Function.update (frame [((x : ℕ) : ℤ), (l : ℤ), (s : ℤ)]) 3 (i : ℤ) with hvars
  set S : Finset Loc := {Loc.word 0, Loc.word (ordAddr n (l + i))} with hSdef
  have h0S : Loc.word 0 ∈ S := by simp [S]
  have ha := evalTo_eTree (M := machine P) (σ := σ) (vars := vars) (S := S) hσ.1 h0S le_rfl
    (evalTo_natVar (i := 0) rfl (by omega)) (evalTo_natVar (i := 1) rfl (by omega))
    (evalTo_natConst 0 (by omega)) (evalTo_natVar (i := 3) rfl (by omega)) hx.le (by omega)
    (by omega) (by omega)
  have hb := evalTo_eOrd (M := machine P) (σ := σ) (vars := vars) (S := S) hσ.1 h0S le_rfl
    (evalTo_natAdd (evalTo_natVar (i := 1) rfl (by omega)) (evalTo_natVar (i := 3) rfl (by omega))
      (by omega)) (by omega)
  have hlt1 := treeAddr_lt hx (show l < n by omega) (show 0 < n by omega) (show i < n by omega)
  have hord : ordAddr n (l + i) ≤ (machine P).wordMax := by
    unfold ordAddr; have : treeBase n = n * n + n + 1 := rfl; omega
  have hsp : Spec (machine P) algorithms
      (.write (eTree (.var 0) (.var 1) 0 (.var 3)) (.read (eOrd (Expr.var 1 + .var 3)))) σ vars
      (fun o => o.store = { σ with mem := Function.update σ.mem (treeAddr n x l 0 i) (σ.mem (ordAddr n (l + i))) } ∧
        o.reads ⊆ S ∧ o.writes = {Loc.word (treeAddr n x l 0 i)} ∧ o.work = 1 ∧ o.depth = 1) :=
    spec_write ha (by omega) (evalTo_read hb hord (by simp [S]) (hσ.2 _))
      (fun r hr => ⟨rfl, hr, rfl, rfl, rfl⟩)
  obtain ⟨o, h, hq⟩ := hsp
  exact ⟨o, h, hq⟩

end PLO

theorem solution : ∃ c : ℕ, ∀ (n : ℕ) (P : Oracle ℝ n) (σ : Store ℝ) (x : Fin n) (l : ℕ)
    (L : List (Fin n)),
    IsReady n σ → L ≠ [] → OrdOK σ l L → x ∉ L →
    (∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∃ p : ℕ, σ.mem (tableAddr n u v) = (p : ℤ) ∧
      cutBase n ≤ p ∧ p + n ≤ roundsBase n) →
    ∃ o, Halts (machine P) algorithms Prog.pPruneOne [((x : ℕ) : ℤ), (l : ℤ), (L.length : ℤ)] σ o ∧
      IsRecursionTree o.store.mem x l L ∧
      o.store.mem (roundsAddr n x l) = (Nat.clog 2 L.length : ℤ) ∧
      (∀ ℓ ∈ o.writes, ℓ ∈ treeCells n x l ∨ ℓ = Loc.word (roundsAddr n x l)) ∧
      (∀ ℓ ∈ o.reads, ℓ ∈ SharedLoc n ∨ ℓ ∈ treeCells n x l ∨
        ℓ ∈ tableCells n L.toFinset L.toFinset ∨ ℓ ∈ ptrCells n σ.mem L.toFinset) ∧
      o.work ≤ c * L.length ∧ o.depth ≤ c * (Nat.clog 2 L.length + 1) := by
  obtain ⟨c0, hloop⟩ := Impl.prune_loop_spec
  refine ⟨c0 + 3, fun n P σ x l L hσ hL hord hxL hptr => ?_⟩
  obtain ⟨hnd, hl, hordv⟩ := hord
  have hs : 1 ≤ L.length := List.length_pos_of_ne_nil hL
  have hx := x.2
  have hrw := PLO.roundsBase_le_W P
  have hcr := cutBase_le_roundsBase (n := n)
  have htc := treeBase_le_cutBase (n := n)
  have htt := table_lt_treeBase (n := n)
  have hnW : n ≤ (machine P).wordMax := by omega
  set s := L.length with hsdef
  have hth : ∀ i, ∃ o, i < s →
      Runs (machine P) algorithms
        (.write (eTree (.var 0) (.var 1) 0 (.var 3)) (.read (eOrd (Expr.var 1 + .var 3)))) σ
          (Function.update (frame [((x : ℕ) : ℤ), (l : ℤ), (s : ℤ)]) 3 (i : ℤ)) o ∧
        o.store = { σ with mem := Function.update σ.mem (treeAddr n x l 0 i) (σ.mem (ordAddr n (l + i))) } ∧
        o.reads ⊆ {Loc.word 0, Loc.word (ordAddr n (l + i))} ∧
        o.writes = {Loc.word (treeAddr n x l 0 i)} ∧ o.work = 1 ∧ o.depth = 1 := by
    intro i
    by_cases hi : i < s
    · obtain ⟨o, ho⟩ := PLO.leaf_thread P σ x l s i hσ (by omega)
      exact ⟨o, fun _ => ho⟩
    · exact ⟨⟨σ, fun _ => 0, ∅, ∅, 0, 0⟩, fun h => absurd h hi⟩
  choose g hg using hth
  have hne_ord : ∀ i < s, ∀ i' < s, Loc.word (treeAddr n x l 0 i) ∉
      ({Loc.word 0, Loc.word (ordAddr n (l + i'))} : Finset Loc) := by
    intro i hi i' hi'
    have := treeAddr_ge (n := n) x l 0 i
    simp only [Finset.mem_insert, Finset.mem_singleton, Loc.word.injEq, not_or]
    unfold treeBase at this
    constructor
    · omega
    · unfold ordAddr; omega
  have hcomp : ((List.range s).map g).Pairwise Compatible := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := s))
    intro a b ha hb hab
    rw [List.mem_range] at ha hb
    obtain ⟨-, -, hra, hwa, -, -⟩ := hg a ha
    obtain ⟨-, -, hrb, hwb, -, -⟩ := hg b hb
    refine ⟨?_, ?_, ?_⟩
    · rw [hwa, hwb, Finset.disjoint_singleton]
      intro h; simp only [Loc.word.injEq] at h
      exact hab (treeAddr_inj (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h).2.2.2
    · rw [hwa, Finset.disjoint_singleton_left]
      exact fun h => hne_ord a ha b hb (hrb h)
    · rw [hwb, Finset.disjoint_singleton_right]
      exact fun h => hne_ord b hb a ha (hra h)
  set vars := frame [((x : ℕ) : ℤ), (l : ℤ), (s : ℤ)] with hvars
  set outs := (List.range s).map g with houts
  have hsp1 := PLO.spec_parFor0 (M := machine P) (Pg := algorithms) (σ := σ) (vars := vars)
    (S := ∅) (Q := fun o => o = parOutcome σ vars ∅ outs) (i := 3)
    (body := .write (eTree (.var 0) (.var 1) 0 (.var 3)) (.read (eOrd (Expr.var 1 + .var 3))))
    (evalTo_natConst 0 (by omega)) (evalTo_natVar (i := 2) rfl (by omega)) g
    (fun k hk => (hg k hk).1) hcomp (fun r hr => by rw [Finset.subset_empty.1 hr])
  obtain ⟨o1, hr1, ho1⟩ := hsp1
  have hdisj := compatible_pairwise_disjoint hcomp
  have hgmem : ∀ k < s, g k ∈ outs := fun k hk => List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
  have hwrites : ∀ o ∈ outs, ∀ ℓ ∈ o.writes, ∃ k < s, ℓ = Loc.word (treeAddr n x l 0 k) := by
    intro o ho ℓ hℓ
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ho
    rw [List.mem_range] at hk
    rw [(hg k hk).2.2.2.1] at hℓ
    exact ⟨k, hk, by simpa using hℓ⟩
  have hnew1 : ∀ k < s, o1.store.mem (treeAddr n x l 0 k) = σ.mem (ordAddr n (l + k)) := by
    intro k hk
    rw [ho1]
    show (parStore σ outs).mem _ = _
    rw [parStore_mem_of _ outs σ hdisj (g k) (hgmem k hk) (by rw [(hg k hk).2.2.2.1]; simp),
      (hg k hk).2.1]
    simp
  have hold1 : ∀ a, a < treeBase n → o1.store.mem a = σ.mem a := by
    intro a ha
    rw [ho1]
    refine parStore_mem_not a outs σ (fun o ho h => ?_)
    obtain ⟨k, hk, e⟩ := hwrites o ho _ h
    simp only [Loc.word.injEq] at e
    have := treeAddr_ge (n := n) x l 0 k
    omega
  have hw1 : ∀ ℓ ∈ o1.writes, ∃ k < s, ℓ = Loc.word (treeAddr n x l 0 k) := by
    intro ℓ h
    rw [ho1] at h
    rcases (mem_foldl_union Outcome.writes ℓ outs ∅).1 h with h | ⟨o, ho, h⟩
    · simp at h
    · exact hwrites o ho ℓ h
  have hrd1 : ∀ ℓ ∈ o1.reads, ∃ k < s,
      ℓ ∈ ({Loc.word 0, Loc.word (ordAddr n (l + k))} : Finset Loc) := by
    intro ℓ h
    rw [ho1] at h
    rcases (mem_foldl_union Outcome.reads ℓ outs ∅).1 h with h | ⟨o, ho, h⟩
    · simp at h
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ho
      rw [List.mem_range] at hk
      exact ⟨k, hk, (hg k hk).2.2.1 h⟩
  have hready1 : IsReady n o1.store := PLO.ready_of_runs hσ hr1 (fun h => by
    obtain ⟨k, -, e⟩ := hw1 _ h
    simp only [Loc.word.injEq] at e
    have := treeAddr_ge (n := n) x l 0 k
    unfold treeBase at this; omega)
  have hv1 : o1.vars = vars := by rw [ho1]; rfl
  have hwk1 : o1.work = s + 1 := by
    rw [ho1]
    show (outs.map Outcome.work).sum + 1 = _
    have : outs.map Outcome.work = List.replicate s 1 := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp [outs], fun w hw => ?_⟩
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hw
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ho
      exact (hg k (List.mem_range.1 hk)).2.2.2.2.1
    rw [this]; simp
  have hdp1 : o1.depth ≤ 2 := by
    rw [ho1]
    show (outs.map Outcome.depth).foldr max 0 + 1 ≤ _
    have := foldr_max_le (l := outs.map Outcome.depth) (D := 1) (fun w hw => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hw
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ho
      exact (hg k (List.mem_range.1 hk)).2.2.2.2.2.le)
    omega
  have htab : ∀ u v : Fin n, o1.store.mem (tableAddr n u v) = σ.mem (tableAddr n u v) :=
    fun u v => hold1 _ (by have := tableAddr_lt u.2 v.2; omega)
  have hptr1 : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∃ p : ℕ, o1.store.mem (tableAddr n u v) = (p : ℤ) ∧
      cutBase n ≤ p ∧ p + n ≤ roundsBase n := fun u hu v hv huv => by
    rw [htab]; exact hptr u hu v hv huv
  have hT1 : TreeUpTo o1.store.mem x l L 0 :=
    ⟨fun i hi => by rw [hnew1 i hi, hordv i hi], fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨o3, hh3, hT3, hR3, hW3, hRd3, hwk3, hdp3⟩ :=
    hloop n P o1.store x l L 0 hready1 hL hnd hl hxL hptr1 (Nat.zero_le _) hT1
  apply spec_of_halts (body := pruneOneBody) rfl
  simp only [pruneOneBody, block]
  refine spec_seq (PLO.spec_of_runs hr1 ?_)
  rw [hv1]
  refine spec_call_halts (S := ∅) (evalListTo_cons (evalTo_natVar (i := 0) rfl (by omega))
    (evalListTo_cons (evalTo_natVar (i := 1) rfl (by omega))
      (evalListTo_cons (evalTo_natConst 0 (by omega))
        (evalListTo_cons (evalTo_natVar (i := 2) rfl (by omega)) evalListTo_nil))))
    (Q' := fun o => o = o3) ⟨o3, hh3, rfl⟩ ?_
  rintro o rfl r hr
  have hr0 : r = ∅ := Finset.subset_empty.1 hr
  subst hr0
  refine ⟨hT3, hR3, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    dsimp only at hℓ
    simp only [Finset.mem_union] at hℓ
    rcases hℓ with h | h
    · obtain ⟨k, hk, rfl⟩ := hw1 ℓ h; left; exact ⟨0, by omega, k, by omega, rfl⟩
    · exact hW3 ℓ h
  · intro ℓ hℓ
    dsimp only at hℓ
    simp only [Finset.mem_union, Finset.empty_union] at hℓ
    rcases hℓ with h | h
    · obtain ⟨k, hk, h⟩ := hrd1 ℓ h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      left
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨l + k, by omega, h⟩
    · rcases hRd3 ℓ h with h | h | h | ⟨u, hu, v, hv, huv, w, hw, e⟩
      · left; exact Or.inl h
      · right; left; exact h
      · right; right; left; exact h
      · right; right; right
        exact ⟨u, hu, v, hv, huv, w, hw, by rw [e, htab]⟩
  · dsimp only
    have e1 : roundSize L.length 0 = L.length := rfl
    rw [e1] at hwk3
    rw [hwk1]
    nlinarith
  · dsimp only
    rw [Nat.sub_zero] at hdp3
    nlinarith
