-- Prove2me | solution 1 for DOPriorityQueue.Construction.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-29T19:18:39.047906+00:00
-- url     : https://prove2.me/submissions/e8bd8af5-e37e-49af-b2ab-63ad3cd216f3

import Definitions.hex_f7.hex_6c.Def_DOPriorityQueue_Construction_EventProcess

set_option autoImplicit false

namespace DOPriorityQueue.Construction

local instance keyLE_total {Ball : Type} : Std.Total (@keyLE Ball) where
  total a b := by
    simp only [keyLE]
    omega

local instance keyLE_trans {Ball : Type} : IsTrans (Record Ball) (@keyLE Ball) where
  trans a b c hab hbc := by
    simp only [keyLE] at *
    omega

private theorem keyAtMost_of_le {Ball : Type} {a b : Record Ball} {x : ℕ × ℕ}
    (hab : keyLE a b) (hb : keyAtMost (b.priority, b.insertedAt) x) :
    keyAtMost (a.priority, a.insertedAt) x := by
  simp only [keyLE, keyAtMost] at *
  omega

private theorem stateAfter_pairwise {Ball : Type} (events : List (Event Ball)) (i : ℕ)
    (q : List (Record Ball)) (hq : q.Pairwise keyLE) :
    (stateAfter i q events).Pairwise keyLE := by
  induction events generalizing i q with
  | nil => exact hq
  | cons e rest ih =>
    cases e with
    | none => exact ih i q hq
    | some op =>
      apply ih
      cases op with
      | insert p v => exact List.Pairwise.orderedInsert ⟨p, i, v⟩ q hq
      | extractMin =>
        cases q with
        | nil => exact List.Pairwise.nil
        | cons r rs => exact hq.of_cons

private def realCalls {Ball : Type} : List (Event Ball) → ℕ
  | [] => 0
  | none :: rest => realCalls rest
  | some _ :: rest => realCalls rest + 1

private theorem stateAfter_append_single {Ball : Type} (events : List (Event Ball))
    (i : ℕ) (q : List (Record Ball)) (e : Event Ball) :
    stateAfter i q (events ++ [e]) =
      stateAfter (i + realCalls events) (stateAfter i q events) [e] := by
  induction events generalizing i q with
  | nil => simp [stateAfter, realCalls]
  | cons first rest ih =>
    cases first with
    | none => exact ih i q
    | some op =>
      simp only [List.cons_append, stateAfter, realCalls]
      rw [ih]
      rw [show i + 1 + realCalls rest = i + (realCalls rest + 1) by omega]

private theorem insertKeys_append_single {Ball : Type} (events : List (Event Ball))
    (i : ℕ) (e : Event Ball) :
    insertKeys i (events ++ [e]) =
      insertKeys i events ++ insertKeys (i + realCalls events) [e] := by
  induction events generalizing i with
  | nil => simp [insertKeys, realCalls]
  | cons first rest ih =>
    cases first with
    | none => exact ih i
    | some op =>
      cases op <;> simp only [List.cons_append, insertKeys, realCalls] <;>
        rw [ih, show i + 1 + realCalls rest = i + (realCalls rest + 1) by omega]

private def countLive {Ball : Type} (q : List (Record Ball)) (x : ℕ × ℕ) : ℕ :=
  (q.filter fun r => decide (keyAtMost (r.priority, r.insertedAt) x)).length

private theorem countLive_insert {Ball : Type} (q : List (Record Ball)) (r : Record Ball)
    (x : ℕ × ℕ) :
    countLive (List.orderedInsert keyLE r q) x =
      countLive q x + if keyAtMost (r.priority, r.insertedAt) x then 1 else 0 := by
  unfold countLive
  rw [((List.perm_orderedInsert keyLE r q).filter
      (fun s => decide (keyAtMost (s.priority, s.insertedAt) x))).length_eq]
  by_cases h : keyAtMost (r.priority, r.insertedAt) x <;> simp [h]

private theorem countLive_extract {Ball : Type} (q : List (Record Ball)) (i : ℕ)
    (hq : q.Pairwise keyLE) (x : ℕ × ℕ) :
    (countLive (queueStep i q .extractMin).1 x : ℤ) = max 0 ((countLive q x : ℤ) - 1) := by
  cases q with
  | nil => simp [queueStep, countLive]
  | cons r rest =>
    by_cases h : keyAtMost (r.priority, r.insertedAt) x
    · simp [queueStep, countLive, h]
    · have hnil : (rest.filter fun s => decide (keyAtMost (s.priority, s.insertedAt) x)) = [] := by
        apply List.filter_eq_nil_iff.2
        intro s hs hpred
        have hle := (List.pairwise_cons.mp hq).1 s hs
        exact h (keyAtMost_of_le hle (of_decide_eq_true hpred))
      simp [queueStep, countLive, h, hnil]

private def netInput {Ball : Type} (events : List (Event Ball)) (x : ℕ × ℕ) (t : ℕ) : ℤ :=
  (insertedAtMost events t x : ℤ) - extractionCount events t

private theorem liveAtMost_succ {Ball : Type} (events : List (Event Ball)) (t : ℕ)
    (ht : t < events.length) (x : ℕ × ℕ) :
    (liveAtMost events (t + 1) x : ℤ) =
      max 0 ((liveAtMost events t x : ℤ) + netInput events x (t + 1) - netInput events x t) := by
  let i := 1 + realCalls (events.take t)
  let q := stateAfter 1 [] (events.take t)
  have hsorted : q.Pairwise keyLE := stateAfter_pairwise _ _ _ List.Pairwise.nil
  have htake := List.take_succ_eq_append_getElem ht
  unfold netInput insertedAtMost liveAtMost extractionCount
  rw [htake, stateAfter_append_single, insertKeys_append_single, List.filter_append,
    List.length_append, List.countP_append]
  change (countLive (stateAfter i q [events[t]]) x : ℤ) =
    max 0 ((countLive q x : ℤ) + _ - _)
  simp only [Nat.cast_add]
  generalize events[t] = e
  cases e with
  | none =>
    simp [stateAfter, insertKeys]
  | some op =>
    cases op with
    | insert p v =>
      change (countLive (List.orderedInsert keyLE ⟨p, i, v⟩ q) x : ℤ) = _
      rw [countLive_insert]
      by_cases h : keyAtMost (p, 1 + realCalls (events.take t)) x <;>
        simp [insertKeys, i, h] <;> omega
    | extractMin =>
      change (countLive (queueStep i q .extractMin).1 x : ℤ) = _
      rw [countLive_extract q i hsorted]
      simp [insertKeys]
      congr 1
      omega

private theorem runningMin_succ (X : ℕ → ℤ) (t : ℕ) :
    runningMin X (t + 1) = min (X (t + 1)) (runningMin X t) := by
  unfold runningMin
  calc
    _ = (insert (t + 1) (Finset.range (t + 1))).inf' (Finset.insert_nonempty _ _) X :=
      Finset.inf'_congr _ Finset.range_add_one (fun _ _ => rfl)
    _ = _ := Finset.inf'_insert (by simp) X

private theorem reflection_identity {Ball : Type} (events : List (Event Ball)) (t : ℕ)
    (ht : t ≤ events.length) (x : ℕ × ℕ) :
    (liveAtMost events t x : ℤ) = netInput events x t - runningMin (netInput events x) t := by
  induction t with
  | zero =>
    simp [runningMin, netInput, liveAtMost, insertedAtMost, extractionCount, stateAfter, insertKeys]
  | succ t ih =>
    rw [liveAtMost_succ events t (by omega) x, ih (by omega), runningMin_succ]
    omega

private theorem runningMin_stability (X Y : ℕ → ℤ) (E : ℤ) (t : ℕ)
    (h : ∀ u ≤ t, |Y u - X u| ≤ E) :
    |runningMin Y t - runningMin X t| ≤ E := by
  induction t with
  | zero => simpa [runningMin] using h 0 le_rfl
  | succ t ih =>
    have htail := abs_le.mp (ih (fun u hu => h u (by omega)))
    have hnext := abs_le.mp (h (t + 1) le_rfl)
    rw [runningMin_succ, runningMin_succ, abs_le]
    omega

theorem _root_.solution {Ball : Type} (events : List (Event Ball)) :
    (∀ t ≤ events.length, ∀ x : ℕ × ℕ,
      (liveAtMost events t x : ℤ) =
        ((insertedAtMost events t x : ℤ) - extractionCount events t) -
          runningMin (fun u => (insertedAtMost events u x : ℤ) - extractionCount events u) t) ∧
    (∀ (Ahat : ℕ → ℕ × ℕ → ℤ) (E : ℤ),
      (∀ t ≤ events.length, ∀ x : ℕ × ℕ, |Ahat t x - insertedAtMost events t x| ≤ E) →
      ∀ t ≤ events.length, ∀ x : ℕ × ℕ,
        |((Ahat t x - extractionCount events t) -
            runningMin (fun u => Ahat u x - extractionCount events u) t) -
          (liveAtMost events t x : ℤ)| ≤ 2 * E) := by
  refine ⟨reflection_identity events, ?_⟩
  intro Ahat E h t ht x
  let X := netInput events x
  let Y (u : ℕ) := Ahat u x - extractionCount events u
  have he (u : ℕ) (hu : u ≤ t) : |Y u - X u| ≤ E := by
    have hh := h u (hu.trans ht) x
    change |Ahat u x - extractionCount events u -
      ((insertedAtMost events u x : ℤ) - extractionCount events u)| ≤ E
    rw [show Ahat u x - extractionCount events u -
      ((insertedAtMost events u x : ℤ) - extractionCount events u) =
        Ahat u x - insertedAtMost events u x by omega]
    exact hh
  have hmin := abs_le.mp (runningMin_stability X Y E t he)
  have hnow := abs_le.mp (he t le_rfl)
  change |Y t - runningMin Y t - (liveAtMost events t x : ℤ)| ≤ 2 * E
  rw [reflection_identity events t ht x, abs_le]
  change -(2 * E) ≤ Y t - runningMin Y t - (X t - runningMin X t) ∧
    Y t - runningMin Y t - (X t - runningMin X t) ≤ 2 * E
  omega

end DOPriorityQueue.Construction
