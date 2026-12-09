-- Prove2me | solution 1 for DynApproxIdx.Main.recursive_errata_terminal_queries
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:10:32.810572+00:00
-- url     : https://prove2.me/submissions/705d9e88-41f8-4f3c-97e6-34e33c30baea

import Definitions.hex_08.hex_90.Def_DynApproxIdx_Main_ErrataTerminalQueries
import Theorems.hex_94.hex_6b.Thm_DynApproxIdx_Main_ordered_terminal_prefix_range
import Theorems.hex_fc.hex_09.Thm_DynApproxIdx_Main_greedy_prefix_edit_search
import Theorems.hex_46.hex_c2.Thm_DynApproxIdx_Main_batched_errata_edit_query
open DynApproxIdx.Main DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets
open DynApproxIdx.Main.GreedyPrefix DynApproxIdx.Main.BatchedErrata DynApproxIdx.Main.TerminalPrefixSearch
open DynApproxIdx.Main.ErrataQueries PMEdits.Main

private theorem filter_range {α : Type} (xs : List α) (test : α → Bool) (a b : ℕ)
    (ab : a≤b) (bound : b≤xs.length)
    (ok : ∀ i (hi : i<xs.length), (test xs[i] = true ↔ a ≤ i ∧ i < b)) :
    xs.filter test = (xs.drop a).take (b-a) := by
  induction xs generalizing a b with
  | nil => simp
  | cons x xs ih =>
    cases a with
    | zero =>
      cases b with
      | zero =>
        simp only [Nat.le_refl,Nat.not_lt_zero,and_false,iff_false] at ok
        apply List.filter_eq_nil_iff.mpr
        intro v hv
        obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
        exact fun e => by have h := (ok i hi);simp_all
      | succ b =>
        have yes : test x := (ok 0 (by simp)).mpr (by simp)
        have tail := ih 0 b (Nat.zero_le _) (by simpa using bound) (by
          intro i hi
          have h := ok (i+1) (by simpa using hi)
          change test xs[i]=true ↔ 0 ≤ i+1 ∧ i+1 < b+1 at h
          simpa using h)
        simpa [List.filter_cons,yes] using congrArg (List.cons x) tail
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        have no : ¬test x := by intro e;have := (ok 0 (by simp)).mp e;omega
        have tail := ih a b (by omega) (by simpa using bound) (by
          intro i hi
          have h := ok (i+1) (by simpa using hi)
          change test xs[i]=true ↔ a+1 ≤ i+1 ∧ i+1 < b+1 at h
          simpa using h)
        simpa [List.filter_cons,no] using tail

private theorem zero_hits (p s : Word) : reports 0 p s = if p <+: s then 1 else 0 := by
  induction p generalizing s with
  | nil => simp [reports,strip]
  | cons x p ih =>
    cases s with
    | nil => simp [reports,strip]
    | cons y s =>
      by_cases h : x=y
      · subst y;simpa [reports,strip] using ih s
      · have no : ¬x::p <+: y::s := by rintro ⟨r,e⟩;exact h (List.cons.inj e).1
        simp [no,reports,strip,h]

private theorem selected (p : Word) (id : ℕ) (xs : List Entry) :
    (((xs.filter (fun e => p <+: e.2)).map Prod.fst).count id) = tally (reports 0 p) id xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    by_cases h : p <+: e.2 <;> by_cases q : e.1=id <;>
      simp [List.filter_cons,tally,value,zero_hits,h,q,List.count_cons,Nat.add_comm] at * <;> omega

private theorem all_entries (xs : List Entry) (id : ℕ) :
    (output (entire xs)).count id=tally (fun _ => 1) id xs := by
  simp only [output,entire,List.drop_zero,Nat.sub_zero,List.take_length]
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    by_cases h : e.1=id <;> simp [List.count_cons,tally,value,h,Nat.add_comm] at * <;> omega

private theorem base_ok (p : Word) (db : List Entry) (id : ℕ) :
    (output (base p db)).count id=tally (reports 0 p) id db := by
  let le (x y : Entry) := decide (x.2 ≤ y.2)
  let es := db.mergeSort le
  let keys := es.map Prod.snd
  have cmp := List.pairwise_mergeSort (le:=le) (by intro a b c;simpa only [le,decide_eq_true_eq] using
      (le_trans : a.2 ≤ b.2 → b.2 ≤ c.2 → a.2 ≤ c.2)) (by intro a b;simpa [le] using le_total a.2 b.2) db
  have so : ∀ i j (hi : i < keys.length) (hj : j < keys.length), i≤j → keys[i]≤keys[j] := by
    intro i j hi hj ij
    rcases lt_or_eq_of_le ij with lt|rfl
    · have h := (List.pairwise_iff_getElem.mp cmp) i j (by simpa [keys,es] using hi) (by simpa [keys,es] using hj) lt
      simpa [le,keys,es] using h
    · rfl
  obtain ⟨ab,hb,range,_⟩ := ordered_terminal_prefix_range p keys so
  have interval := filter_range es (fun e => decide (p <+: e.2)) (run false p keys).1 (run true p keys).1 ab
    (by simpa [keys] using hb) (by
      intro i hi
      have h := (range i (by simpa [keys] using hi)).symm
      have keyeq : keys[i]'(by simpa [keys] using hi) = es[i].2 := List.getElem_map ..
      rw [keyeq] at h
      simpa only [decide_eq_true_eq] using h)
  change (((es.drop (run false p keys).1).take ((run true p keys).1-(run false p keys).1)).map Prod.fst).count id = _
  rw [←interval,selected]
  exact ((List.mergeSort_perm db le).map _).sum_eq
private theorem same_depth_shrinks (p : Word) (db child : List Entry) (q : Word)
    (h : Call.same q child∈sameDepth p db) : q.length < p.length := by
  cases p with
  | nil => simp [sameDepth] at h
  | cons x ps =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨ys,_,m⟩ := List.mem_flatMap.mp h
      simp [other] at m
    · obtain ⟨i,_,e⟩ := List.mem_map.mp h
      cases e
      simp

private theorem same_shrinks (r p : Word) (db child : List Entry) (q : Word)
    (h : Call.same q child∈batch r p db) : q.length<p.length := by
  rcases List.mem_append.mp h with h|h
  · rcases List.mem_append.mp h with h|h
    · obtain ⟨_,_,e⟩ := List.mem_map.mp h
      cases e
    · obtain ⟨ys,_,m⟩ := List.mem_flatMap.mp h
      unfold late at m
      split at m
      · simp at m
      · obtain ⟨_,_,e⟩ := List.mem_map.mp m
        cases e
  · obtain ⟨i,_,m⟩ := List.mem_flatMap.mp h
    have le := same_depth_shrinks _ _ _ _ m
    simp only [List.length_drop] at le
    omega

private theorem score_empty (k : ℕ) (s : Word) : reports k [] s=1 := by cases k <;> simp [reports,strip]
private theorem layer_ok (lower : Word → List Entry → List Slice) (k : ℕ)
    (lowspec : ∀ p db id, ((lower p db).flatMap output).count id=tally (reports k p) id db)
    (fuel : ℕ) (p : Word) (db : List Entry) (id : ℕ) (enough : p.length ≤ fuel) :
    ((layer lower fuel p db).flatMap output).count id=tally (reports (k+1) p) id db := by
  induction fuel generalizing p db with
  | zero =>
    have e : p=[] := List.length_eq_zero_iff.mp (by omega)
    subst p
    have eq : reports (k+1) []=(fun _ => 1) := funext (score_empty _)
    simpa [layer,eq] using all_entries db id
  | succ f ih =>
    let r := MajorityReference.heavy (db.map Prod.snd)
    let eval (c : Call) : List Slice :=
      match c with
      | .all xs => [entire xs]
      | .less q xs => lower q xs
      | .same q xs => layer lower f q xs
    change ((((batch r p db).flatMap eval).flatMap output).count id)=_
    rw [List.flatMap_assoc,List.count_flatMap,←batched_errata_edit_query r p db k id]
    apply congrArg List.sum
    apply List.map_congr_left
    intro c hc
    cases c with
    | all xs => simpa [eval,result] using all_entries xs id
    | less q xs => exact lowspec q xs id
    | same q xs => exact ih q xs (by have := same_shrinks r p db xs q hc;omega)

private theorem located (k : ℕ) (p : Word) (db : List Entry) (id : ℕ) :
    ((locate k p db).flatMap output).count id=tally (reports k p) id db := by
  induction k generalizing p db id with
  | zero => simpa [locate] using base_ok p db id
  | succ k ih => exact layer_ok (locate k) k ih _ p db id (by rfl)

private theorem score_positive (f : Word → ℕ) (id : ℕ) (db : List Entry) :
    0 < tally f id db ↔ ∃ w, (id,w)∈db ∧ 0 < f w := by
  induction db with
  | nil => simp [tally]
  | cons e es ih =>
    rcases e with ⟨j,s⟩
    change 0 < value f id (j,s)+tally f id es ↔ _
    by_cases h : j=id
    · subst j
      simp [value,Nat.add_pos_iff_pos_or_pos,ih,List.mem_cons,and_or_left,exists_or]
    · simp [value,h,Ne.symm h,ih,List.mem_cons]

private theorem score_upper (k : ℕ) (p : Word) (id : ℕ) (db : List Entry) :
    tally (reports k p) id db ≤ (db.map Prod.fst).count id * 3^k := by
  induction db with
  | nil => simp [tally]
  | cons e es ih =>
    have bound := (greedy_prefix_edit_search k p e.2).2.1
    change value _ _ e + tally _ _ es ≤ _
    by_cases h : e.1=id <;> simp [value,h,List.count_cons,Nat.add_mul] <;> omega

theorem solution (k : ℕ) (p : Word) (db : List Entry) (id : ℕ) :
    let out := (locate k p db).flatMap output
    (id∈out ↔ ∃ s, (id,s)∈db ∧ ∃ t ≤ s.length, ed p (s.take t) ≤ k) ∧
    out.count id = tally (reports k p) id db ∧
    out.count id ≤ (db.map Prod.fst).count id * 3^k := by
  have count := located k p db id
  refine ⟨?_,count,count ▸ score_upper k p id db⟩
  rw [←List.count_pos_iff,count,score_positive]
  exact exists_congr fun s => and_congr_right (fun _ => (greedy_prefix_edit_search k p s).1)
