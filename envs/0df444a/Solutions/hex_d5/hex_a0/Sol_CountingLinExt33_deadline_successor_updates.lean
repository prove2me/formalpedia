-- Prove2me | solution 1 for CountingLinExt33.deadline_successor_updates
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T14:11:58.287767+00:00
-- url     : https://prove2.me/submissions/f87dbd1f-4e9b-4d21-9feb-16d0f58c2ca8

import Mathlib
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders

section -- DeadlineTransitionDelivery


open CountingLinExt33.Main
open scoped BigOperators

namespace CountingLinExt33.Transition

/-- One deadline bucket or one core element. The bucket `none` represents infinity. -/
abbrev Move (n : ℕ) := Option (Fin n) ⊕ Fin n

/-- Queries used to generate a successor. All their results are ordinary executable data. -/
structure Queries (n : ℕ) where
  inCore : Fin n → Bool
  inUpperCore : Fin n → Bool
  isIdeal : Finset (Fin n) → Bool
  release : Finset (Fin n) → Option (Fin n) → ℕ

/-- Specification of a query table for the published order and pattern. -/
structure Matches {n : ℕ} (q : Queries n) (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (g : Fin n → Option (Fin n)) (hg : Compatible P B g) : Prop where
  inCore : ∀ x, q.inCore x = true ↔ x ∈ core B
  inUpperCore : ∀ x, q.inUpperCore x = true ↔ x ∈ upperCore P B
  isIdeal : ∀ I, q.isIdeal I = true ↔ IdealOn (patternOrder P B g hg) (core B) I
  release : ∀ I c, q.release I c = released P B g I c

def decrement {n : ℕ} (c : Option (Fin n)) (s : DPState n) : DPState n :=
  (s.1, Function.update s.2 c
    ⟨(s.2 c).val - 1, lt_of_le_of_lt (Nat.sub_le ..) (s.2 c).isLt⟩)

def increasedCount {n : ℕ} (q : Queries n) (s : DPState n)
    (x : Fin n) (c : Option (Fin n)) : ℕ :=
  (s.2 c).val + (q.release (insert x s.1) c - q.release s.1 c)

/-- The eligibility test includes the finite-coordinate bounds required by the published state type. -/
def CoreEnabled {n : ℕ} (q : Queries n) (s : DPState n) (x : Fin n) : Prop :=
  q.inCore x = true ∧ x ∉ s.1 ∧ q.isIdeal (insert x s.1) = true ∧
    (q.inUpperCore x = true → (s.2 (some x)).val = 0) ∧
    ∀ c, q.release s.1 c ≤ q.release (insert x s.1) c ∧ increasedCount q s x c < n + 1

instance {n : ℕ} (q : Queries n) (s : DPState n) (x : Fin n) :
    Decidable (CoreEnabled q s x) := by
  unfold CoreEnabled
  infer_instance

/-- Test one move and construct its unique successor directly on success. -/
def next {n : ℕ} (q : Queries n) (s : DPState n) : Move n → Option (DPState n)
  | .inl c => if 0 < (s.2 c).val then some (decrement c s) else none
  | .inr x => if h : CoreEnabled q s x then
      some (insert x s.1, fun c => ⟨increasedCount q s x c, (h.2.2.2.2 c).2⟩)
    else none

def weight {n : ℕ} (s : DPState n) : Move n → ℕ
  | .inl c => (s.2 c).val
  | .inr _ => 1

theorem next_anti_iff {n : ℕ} (q : Queries n) (s t : DPState n) (c : Option (Fin n)) :
    next q s (.inl c) = some t ↔ AntichainStep c s t := by
  by_cases hc : 0 < (s.2 c).val
  · have hdec : AntichainStep c s (decrement c s) := by
      refine ⟨hc, rfl, ?_, ?_⟩
      · have h := Nat.sub_add_cancel (show 1 ≤ (s.2 c).val from hc)
        simpa [decrement] using h
      · intro d hd
        simp [decrement, Function.update_of_ne hd]
    simp only [next, if_pos hc, Option.some.injEq]
    constructor
    · rintro rfl
      exact hdec
    · intro h
      apply Prod.ext (hdec.2.1.trans h.2.1.symm)
      funext d
      by_cases hd : d = c
      · subst d
        apply Fin.ext
        have hh := h.2.2.1
        have hhd := hdec.2.2.1
        omega
      · exact (hdec.2.2.2 d hd).trans (h.2.2.2 d hd).symm
  · simp only [next, if_neg hc, reduceCtorEq, false_iff]
    exact fun h => hc h.1

theorem core_enabled_of_step {n : ℕ} {q : Queries n}
    {P : PartialOrder (Fin n)} {B : Finset (Fin n)}
    {g : Fin n → Option (Fin n)} {hg : Compatible P B g} (hq : Matches q P B g hg)
    {s t : DPState n} {x : Fin n} (h : CoreStep P B g hg x s t) :
    CoreEnabled q s x := by
  rcases h with ⟨hcore, hnew, hset, hideal, hupper, hcount⟩
  refine ⟨(hq.inCore _).2 hcore, hnew, (hq.isIdeal _).2 (hset ▸ hideal),
    fun hu => hupper ((hq.inUpperCore _).1 hu), ?_⟩
  intro c
  have hm := (hcount c).1
  have ht := (hcount c).2
  rw [hset] at hm ht
  simp only [hq.release, increasedCount]
  exact ⟨hm, ht ▸ (t.2 c).isLt⟩

theorem next_core_iff {n : ℕ} {q : Queries n} {P : PartialOrder (Fin n)}
    {B : Finset (Fin n)} {g : Fin n → Option (Fin n)} {hg : Compatible P B g}
    (hq : Matches q P B g hg) (s t : DPState n) (x : Fin n) :
    next q s (.inr x) = some t ↔ CoreStep P B g hg x s t := by
  by_cases h : CoreEnabled q s x
  · let u : DPState n :=
      (insert x s.1, fun c => ⟨increasedCount q s x c, (h.2.2.2.2 c).2⟩)
    have hn : next q s (.inr x) = some u := by simp [next, h, u]
    have hu : CoreStep P B g hg x s u := by
      rcases h with ⟨hcore, hnew, hideal, hupper, hcount⟩
      refine ⟨(hq.inCore _).1 hcore, hnew, rfl, (hq.isIdeal _).1 hideal,
        fun hx => hupper ((hq.inUpperCore _).2 hx), ?_⟩
      intro c
      have hc := (hcount c).1
      simpa [u, increasedCount, hq.release] using hc
    rw [hn, Option.some.injEq]
    constructor
    · rintro rfl
      exact hu
    · intro ht
      apply Prod.ext (hu.2.2.1.trans ht.2.2.1.symm)
      funext c
      apply Fin.ext
      rw [(hu.2.2.2.2.2 c).2, (ht.2.2.2.2.2 c).2, hu.2.2.1, ht.2.2.1]
  · simp only [next, dif_neg h, reduceCtorEq, false_iff]
    exact fun ht => h (core_enabled_of_step hq ht)

/-- The published weight is the sum of the contributions of the explicit move choices. -/
theorem edge_eq_sum_moves {n : ℕ} {q : Queries n} {P : PartialOrder (Fin n)}
    {B : Finset (Fin n)} {g : Fin n → Option (Fin n)} {hg : Compatible P B g}
    (hq : Matches q P B g hg) (s t : DPState n) :
    dpEdge P B g hg s t =
      ∑ m : Move n, if next q s m = some t then weight s m else 0 := by
  classical
  rw [Fintype.sum_sum_type]
  simp [dpEdge, next_anti_iff, next_core_iff hq, weight]

def enabledMoves {n : ℕ} (q : Queries n) (s : DPState n) : Finset (Move n) :=
  Finset.univ.filter (fun m => (next q s m).isSome)

theorem enabledMoves_card_le {n : ℕ} (q : Queries n) (s : DPState n) :
    (enabledMoves q s).card ≤ 2 * n + 1 := by
  have h := Finset.card_filter_le (s := (Finset.univ : Finset (Move n)))
    (fun m => (next q s m).isSome)
  simpa [enabledMoves, Fintype.card_sum, Fintype.card_option, two_mul,
    add_assoc, add_left_comm, add_comm] using h

theorem edge_eq_sum_enabled {n : ℕ} {q : Queries n} {P : PartialOrder (Fin n)}
    {B : Finset (Fin n)} {g : Fin n → Option (Fin n)} {hg : Compatible P B g}
    (hq : Matches q P B g hg) (s t : DPState n) :
    dpEdge P B g hg s t =
      ∑ m ∈ enabledMoves q s, if next q s m = some t then weight s m else 0 := by
  classical
  rw [edge_eq_sum_moves hq, enabledMoves, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  cases hm : next q s m <;> simp [hm]

/-- Only active source states and enabled move choices occur in a layer update. -/
theorem paths_step_from_active {n : ℕ} {q : Queries n} {P : PartialOrder (Fin n)}
    {B : Finset (Fin n)} {g : Fin n → Option (Fin n)} {hg : Compatible P B g}
    (hq : Matches q P B g hg) (l : ℕ) (t : DPState n) (active : Finset (DPState n))
    (ha : ∀ s, s ∉ active → dpPaths P B g hg l s = 0) :
    dpPaths P B g hg (l + 1) t =
      ∑ s ∈ active, ∑ m ∈ enabledMoves q s,
        if next q s m = some t then dpPaths P B g hg l s * weight s m else 0 := by
  classical
  have hsource :
      (∑ s : DPState n, dpPaths P B g hg l s * dpEdge P B g hg s t) =
        ∑ s ∈ active, dpPaths P B g hg l s * dpEdge P B g hg s t := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro s _ hs
    simp [ha s hs]
  rw [dpPaths, hsource]
  apply Finset.sum_congr rfl
  intro s _
  rw [edge_eq_sum_enabled hq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : next q s m = some t <;> simp_all

#print axioms next_anti_iff
#print axioms next_core_iff
#print axioms enabledMoves_card_le
#print axioms edge_eq_sum_enabled
#print axioms paths_step_from_active

end CountingLinExt33.Transition


open CountingLinExt33.Main
open scoped BigOperators

namespace CountingLinExt33.Transition

/-- Compute the needed tests and counts from strict-comparability tables. -/
def fromMatrices {n : ℕ} (B : Finset (Fin n)) (g : Fin n → Option (Fin n))
    (orderLt patternLt : Fin n → Fin n → Bool) : Queries n where
  inCore x := decide (x ∉ B)
  inUpperCore x := decide (∃ v : Fin n, v ∈ B ∧ x ∉ B ∧ orderLt v x = true)
  isIdeal I := decide ((∀ y : Fin n, y ∈ I → y ∉ B) ∧
    ∀ y : Fin n, y ∈ I → ∀ x : Fin n, x ∉ B → patternLt x y = true → x ∈ I)
  release I c := (B.filter (fun v => g v = c ∧
    ∀ x : Fin n, x ∉ B → orderLt x v = true → x ∈ I)).card

theorem matrices_match {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
    (orderLt patternLt : Fin n → Fin n → Bool)
    (horder : ∀ x y, orderLt x y = true ↔ P.lt x y)
    (hpattern : ∀ x y, patternLt x y = true ↔ (patternOrder P B g hg).lt x y) :
    Matches (fromMatrices B g orderLt patternLt) P B g hg := by
  classical
  have hcore (x : Fin n) : x ∈ core B ↔ x ∉ B := by simp [core]
  constructor
  · intro x
    simp [fromMatrices, hcore]
  · intro x
    simp only [fromMatrices, decide_eq_true_eq, horder, upperCore,
      Finset.mem_biUnion, successors, Finset.mem_filter, hcore]
  · intro I
    simp only [fromMatrices, decide_eq_true_eq, hpattern, IdealOn, Finset.subset_iff, hcore]
  · intro I c
    unfold released
    change Finset.card _ = Finset.card _
    apply congrArg Finset.card
    ext v
    simp only [Finset.mem_filter, horder, Finset.subset_iff, predecessors, hcore]
    constructor
    · rintro ⟨hv, hvc, hsub⟩
      exact ⟨hv, hvc, fun _ hx => hsub _ hx.1 hx.2⟩
    · rintro ⟨hv, hvc, hsub⟩
      exact ⟨hv, hvc, fun x hnx hlt => hsub ⟨hnx, hlt⟩⟩

/-- This list tests each bucket and each core index exactly once. -/
def moveList (n : ℕ) : List (Move n) :=
  .inl none :: ((List.finRange n).map (fun x => .inl (some x)) ++
    (List.finRange n).map Sum.inr)

theorem moveList_length (n : ℕ) : (moveList n).length = 2 * n + 1 := by
  simp [moveList]; omega

theorem moveList_nodup (n : ℕ) : (moveList n).Nodup := by
  simp only [moveList, List.nodup_cons, List.mem_append, List.mem_map,
    List.nodup_append]
  constructor
  · simp
  · refine ⟨?_, ?_, ?_⟩
    · exact (List.nodup_finRange n).map (fun _ _ h => Option.some.inj (Sum.inl.inj h))
    · exact (List.nodup_finRange n).map (fun _ _ h => Sum.inr.inj h)
    · simp

theorem moveList_complete (n : ℕ) (m : Move n) : m ∈ moveList n := by
  rcases m with (c | x)
  · cases c <;> simp [moveList]
  · simp [moveList]

/-- Emit the weighted destination updates of one active source state. -/
def updates {n : ℕ} (q : Queries n) (s : DPState n) (count : ℕ) :
    List (DPState n × ℕ) :=
  (moveList n).filterMap fun m => (next q s m).map fun t => (t, count * weight s m)

theorem updates_length_le {n : ℕ} (q : Queries n) (s : DPState n) (count : ℕ) :
    (updates q s count).length ≤ 2 * n + 1 := by
  rw [← moveList_length]
  exact List.length_filterMap_le ..

/-- Exact total directed to a particular destination by a list of update entries. -/
def updateMass {n : ℕ} (t : DPState n) (entries : List (DPState n × ℕ)) : ℕ :=
  (entries.map fun u => if u.1 = t then u.2 else 0).sum

private theorem sum_updates_aux {n : ℕ} (q : Queries n) (s t : DPState n) (count : ℕ)
    (L : List (Move n)) :
    updateMass t (L.filterMap fun m => (next q s m).map fun u => (u, count * weight s m)) =
      (L.map fun m => if next q s m = some t then count * weight s m else 0).sum := by
  induction L with
  | nil => rfl
  | cons m L ih =>
      cases h : next q s m <;> simp [h, updateMass] at ih ⊢ <;> rw [ih]

private theorem moveList_toFinset (n : ℕ) : (moveList n).toFinset = Finset.univ := by
  ext m
  simp [moveList_complete]

theorem updates_mass_eq {n : ℕ} {q : Queries n} {P : PartialOrder (Fin n)}
    {B : Finset (Fin n)} {g : Fin n → Option (Fin n)} {hg : Compatible P B g}
    (hq : Matches q P B g hg) (s t : DPState n) (count : ℕ) :
    updateMass t (updates q s count) = count * dpEdge P B g hg s t := by
  classical
  rw [updates, sum_updates_aux, edge_eq_sum_moves hq, Finset.mul_sum]
  rw [← moveList_toFinset n, List.sum_toFinset _ (moveList_nodup n)]
  congr 1
  apply List.map_congr_left
  intro m _
  by_cases h : next q s m = some t <;> simp [h]

#print axioms matrices_match
#print axioms moveList_nodup
#print axioms updates_length_le
#print axioms updates_mass_eq

end CountingLinExt33.Transition

/--
Keigo Oka, *Counting Linear Extensions Faster than 2^n*, STOC 2027 submission
#725, Section 3.3, p. 5. Each choice emits at most one update. The sum of the
weights directed to any destination recovers the published DP edge exactly.
-/
theorem CountingLinExt33.deadline_successor_updates_checked (n : ℕ) (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (g : Fin n → Option (Fin n))
    (hg : CountingLinExt33.Main.Compatible P B g)
    (R Q : Fin n → Fin n → Bool)
    (hR : ∀ i j, R i j = true ↔ P.lt i j)
    (hQ : ∀ i j, Q i j = true ↔ (CountingLinExt33.Main.patternOrder P B g hg).lt i j) :
    ∃ emit : CountingLinExt33.Main.DPState n → ℕ → List (CountingLinExt33.Main.DPState n × ℕ),
      (∀ s a, (emit s a).length ≤ 2 * n + 1) ∧
      (∀ s a t, ((emit s a).map (fun u => if u.1 = t then u.2 else 0)).sum =
        a * CountingLinExt33.Main.dpEdge P B g hg s t) := by
  let q := CountingLinExt33.Transition.fromMatrices B g R Q
  have h := CountingLinExt33.Transition.matrices_match P B g hg R Q hR hQ
  exact ⟨CountingLinExt33.Transition.updates q,
    CountingLinExt33.Transition.updates_length_le q,
    fun s a t => CountingLinExt33.Transition.updates_mass_eq h s t a⟩

#print axioms CountingLinExt33.deadline_successor_updates_checked

end

namespace CountingLinExt33

theorem _root_.solution (n : ℕ) (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (g : Fin n → Option (Fin n))
    (hg : CountingLinExt33.Main.Compatible P B g)
    (R Q : Fin n → Fin n → Bool)
    (hR : ∀ i j, R i j = true ↔ P.lt i j)
    (hQ : ∀ i j, Q i j = true ↔ (CountingLinExt33.Main.patternOrder P B g hg).lt i j) :
    ∃ emit : CountingLinExt33.Main.DPState n → ℕ → List (CountingLinExt33.Main.DPState n × ℕ),
      (∀ s a, (emit s a).length ≤ 2 * n + 1) ∧
      (∀ s a t, ((emit s a).map (fun u => if u.1 = t then u.2 else 0)).sum =
        a * CountingLinExt33.Main.dpEdge P B g hg s t) := CountingLinExt33.deadline_successor_updates_checked n P B g hg R Q hR hQ

end CountingLinExt33
