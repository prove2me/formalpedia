-- Prove2me | solution 1 for AIWorkflow.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:57:36.2303+00:00
-- url     : https://prove2.me/submissions/08e4766e-9ba4-4010-92f8-fc959c1c696f

import Mathlib
import Definitions.hex_9f.hex_bf.Def_AIWorkflow_fragmentationIndex

open AIWorkflow

open Finset
open scoped Classical

variable {m : ℕ}

private noncomputable def runs (f : Fin m → Bool) :=
  (univ : Finset (Fin m)).powerset.filter (IsMaximalSuccessInterval f)

private def joined (f : Fin m → Bool) (i j : Fin m) :=
  ∀ k, (i ≤ k ∧ k ≤ j) ∨ (j ≤ k ∧ k ≤ i) → f k = false

private noncomputable def block (f : Fin m → Bool) (i : Fin m) :=
  univ.filter (joined f i)

private theorem in_block {f : Fin m → Bool} {i j : Fin m} : j ∈ block f i ↔ joined f i j := by
  simp [block]

private theorem block_mem {f : Fin m → Bool} {i : Fin m} (hi : f i = false) :
    block f i ∈ runs f := by
  simp only [runs, mem_filter, mem_powerset, subset_univ, true_and]
  refine ⟨⟨i, in_block.mpr (fun k hk => by rwa [show k = i by omega])⟩, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hc hab hbc
    apply in_block.mpr
    intro k hk
    by_cases h : (i ≤ k ∧ k ≤ a) ∨ (a ≤ k ∧ k ≤ i)
    · exact in_block.mp ha k h
    · exact in_block.mp hc k (by omega)
  · intro j hj
    exact in_block.mp hj j (by omega)
  · intro j hj k hk
    by_cases e : f k = true
    · exact Or.inr e
    left
    apply in_block.mpr
    intro l hl
    by_cases h : l = k
    · subst l; simpa using e
    exact in_block.mp hj l (by omega)
  · intro j hj k hk
    by_cases e : f k = true
    · exact Or.inr e
    left
    apply in_block.mpr
    intro l hl
    by_cases h : l = k
    · subst l; simpa using e
    exact in_block.mp hj l (by omega)

private theorem weight_nn (W : Workflow m) (f : Fin m → Bool) : 0 ≤ failurePatternWeight W f := by
  apply prod_nonneg
  intro i _
  split
  · exact sub_nonneg.mpr (W.success_le_one i)
  · exact (W.success_pos i).le

private theorem all_success (W : Workflow m) (s : Finset (Fin m)) :
    (∑ f : Fin m → Bool, if ∀ i ∈ s, f i = false then failurePatternWeight W f else 0) =
      ∏ i ∈ s, W.success i := by
  let g := fun (i : Fin m) (b : Bool) =>
    if i ∈ s ∧ b = true then (0 : ℝ) else if b then 1 - W.success i else W.success i
  calc
    _ = ∑ f : Fin m → Bool, ∏ i, g i (f i) := by
      apply sum_congr rfl
      intro f _
      split
      next h =>
        apply prod_congr rfl
        intro i _
        simp only [g, if_neg (show ¬ (i ∈ s ∧ f i = true) by
          rintro ⟨hi,hf⟩; simp [h i hi] at hf)]
      next h =>
        push Not at h
        obtain ⟨i, hi, hf⟩ := h
        exact (prod_eq_zero (mem_univ i) (by simp [g, hi, hf])).symm
    _ = ∏ i, ∑ b : Bool, g i b := (Fintype.prod_sum g).symm
    _ = ∏ i, if i ∈ s then W.success i else 1 := by
      apply prod_congr rfl
      intro i _
      by_cases h : i ∈ s <;> simp [Fintype.sum_bool, g, h]
    _ = _ := by rw [← prod_filter]; simp

private theorem total_weight (W : Workflow m) :
    (∑ f, failurePatternWeight W f) = 1 := by simpa using all_success W ∅

private theorem mem_of_join {f : Fin m → Bool} {C : Finset (Fin m)}
    (hC : IsMaximalSuccessInterval f C) {i j : Fin m} (hi : i ∈ C) (h : joined f i j) : j ∈ C := by
  rcases lt_trichotomy i j with l | e | r
  · let k : Fin m := ⟨j.val - 1, by omega⟩
    have hk : k.val + 1 = j.val := by unfold k; simp; omega
    have hj : joined f i k := fun x hx => h x (by omega)
    exact (hC.2.2.2.2 k (mem_of_join hC hi hj) j hk).resolve_right (by simp [h j (by omega)])
  · exact e ▸ hi
  · let k : Fin m := ⟨j.val + 1, by omega⟩
    have hk : j.val + 1 = k.val := rfl
    have hj : joined f i k := fun x hx => h x (by omega)
    exact (hC.2.2.2.1 k (mem_of_join hC hi hj) j hk).resolve_right (by simp [h j (by omega)])
termination_by (i.val - j.val) + (j.val - i.val)
decreasing_by all_goals omega

private theorem run_eq {f : Fin m → Bool} {C : Finset (Fin m)} (hc : C ∈ runs f)
    {i : Fin m} (hi : i ∈ C) : block f i = C := by
  have h := (mem_filter.mp hc).2
  ext j
  rw [in_block]
  refine ⟨mem_of_join h hi, ?_⟩
  intro hj k hk
  apply h.2.2.1
  rcases hk with hk|hk
  · exact h.2.1 _ _ _ hi hj hk.1 hk.2
  · exact h.2.1 _ _ _ hj hi hk.1 hk.2

private noncomputable def bill (W : Workflow m) (f : Fin m → Bool) (i : Fin m) :=
  if f i then min (W.manualTime i) (1 / W.success i) else
    W.manualTime i * (min 1 (∑ j ∈ block f i, W.manualTime j) / (∑ j ∈ block f i, W.manualTime j))

private theorem bill_bounds (W : Workflow m) (f : Fin m → Bool) (i : Fin m) :
    0 ≤ bill W f i ∧ bill W f i ≤ W.manualTime i := by
  unfold bill
  have hi := W.manualTime_nonneg i
  split
  · exact ⟨le_min hi (one_div_pos.mpr (W.success_pos i)).le, min_le_left _ _⟩
  have hs := sum_nonneg (s := block f i) (fun j _ => W.manualTime_nonneg j)
  refine ⟨mul_nonneg hi (div_nonneg (le_min zero_le_one hs) hs), mul_le_of_le_one_right hi ?_⟩
  rcases hs.eq_or_lt with h|h
  · simp [← h]
  exact (div_le_iff₀ h).mpr (by simpa using min_le_right (1:ℝ) (∑ j ∈ block f i, W.manualTime j))

private theorem run_bill (W : Workflow m) {f : Fin m → Bool} {C : Finset (Fin m)}
    (hc : C ∈ runs f) : (∑ i ∈ C, bill W f i) = min 1 (∑ i ∈ C, W.manualTime i) := by
  have hs := sum_nonneg (s := C) (fun j _ => W.manualTime_nonneg j)
  calc
    _ = ∑ i ∈ C, W.manualTime i * (min 1 (∑ j ∈ C, W.manualTime j) /
        (∑ j ∈ C, W.manualTime j)) := by
      apply sum_congr rfl
      intro i hi
      simp [bill, (mem_filter.mp hc).2.2.2.1 i hi, run_eq hc hi]
    _ = _ := by
      rw [← sum_mul]
      rcases hs.eq_or_lt with h|h
      · simp [← h]
      exact mul_div_cancel₀ _ h.ne'

private theorem realized_eq (W : Workflow m) (f : Fin m → Bool) :
    realizedFragmentation W f = ∑ i, bill W f i := by
  change (∑ i, if f i then min (W.manualTime i) (1 / W.success i) else 0) +
    (∑ C ∈ runs f, min 1 (∑ i ∈ C, W.manualTime i)) = _
  have eq : (∑ C ∈ runs f, min 1 (∑ i ∈ C, W.manualTime i)) =
      ∑ C ∈ runs f, ∑ i, if i ∈ C then bill W f i else 0 := by
    apply sum_congr rfl
    intro C hc
    rw [← run_bill W hc, ← sum_filter]
    simp
  rw [eq, sum_comm (s := runs f), ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases e : f i with
  | true =>
    have he (C) (hc : C ∈ runs f) : i ∉ C := fun hi => by
      have := (mem_filter.mp hc).2.2.2.1 i hi
      simp [e] at this
    rw [sum_eq_zero (fun C hc => if_neg (he C hc))]
    simp [bill, e]
  | false =>
    rw [sum_eq_single_of_mem (block f i) (block_mem e)]
    · have hi : i ∈ block f i := in_block.mpr (fun k hk => by rwa [show k = i by omega])
      simp [e, hi]
    · exact fun C hc h => if_neg (fun hi => h (run_eq hc hi).symm)

private noncomputable def extra (W : Workflow m) (f : Fin m → Bool) (i : Fin m) : ℝ :=
  if f i then 1 + 1 / W.success i else 0

private theorem ai_bill (W : Workflow m) (f : Fin m → Bool) (s : Finset (Fin m))
    (hs : ∀ i ∈ s, ∀ j ∈ s, ∀ k, i ≤ k → k ≤ j → k ∈ s) :
    (∑ i ∈ s, bill W f i) ≤ 1 + ∑ i ∈ s, extra W f i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, f i = true
    · obtain ⟨i, hi, hf⟩ := h
      let l := s.filter (· < i)
      let r := s.filter (i < ·)
      have hl : l ⊂ s := ⟨filter_subset _ _, fun hh => lt_irrefl i (mem_filter.mp (hh hi)).2⟩
      have hr : r ⊂ s := ⟨filter_subset _ _, fun hh => lt_irrefl i (mem_filter.mp (hh hi)).2⟩
      have ll := ih l hl (fun a ha b hb k ak kb => mem_filter.mpr
        ⟨hs a (hl.1 ha) b (hl.1 hb) k ak kb, lt_of_le_of_lt kb (mem_filter.mp hb).2⟩)
      have rr := ih r hr (fun a ha b hb k ak kb => mem_filter.mpr
        ⟨hs a (hr.1 ha) b (hr.1 hb) k ak kb, lt_of_lt_of_le (mem_filter.mp ha).2 ak⟩)
      have splitSum (g : Fin m → ℝ) : (∑ j ∈ s, g j) = g i + ((∑ j ∈ l, g j) + ∑ j ∈ r, g j) := by
        have hdisj : Disjoint l r := disjoint_left.mpr fun j hj hk =>
          lt_asymm (mem_filter.mp hj).2 (mem_filter.mp hk).2
        have hset : l ∪ r = s.erase i := by
          ext j
          simp only [l, r, mem_union, mem_filter, mem_erase]
          grind
        rw [← sum_union hdisj, hset, add_sum_erase _ _ hi]
      rw [splitSum, splitSum (extra W f)]
      have b : bill W f i ≤ 1 / W.success i := by simp [bill, hf]
      have e : extra W f i = 1 + 1 / W.success i := if_pos hf
      linarith
    · push Not at h
      have hf (i) (hi : i ∈ s) : f i = false := by simpa using h i hi
      rw [sum_eq_zero (f := extra W f) (fun i hi => by simp [extra, hf i hi]), add_zero]
      obtain he|⟨i,hi⟩ := s.eq_empty_or_nonempty
      · simp [he]
      have sub : s ⊆ block f i := by
        intro j hj
        apply in_block.mpr
        intro k hk
        exact hf k (hk.elim (fun h => hs i hi j hj k h.1 h.2) (fun h => hs j hj i hi k h.1 h.2))
      exact (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => (bill_bounds W f j).1)).trans
        ((run_bill W (block_mem (hf i hi))).le.trans (min_le_left _ _))

private noncomputable def meanBill (W : Workflow m) (i : Fin m) :=
  ∑ f, failurePatternWeight W f * bill W f i

private theorem mean_extra (W : Workflow m) (i : Fin m) :
    (∑ f, failurePatternWeight W f * extra W f i) = 1 / W.success i - W.success i := by
  have hs : (∑ f : Fin m → Bool, if f i = false then failurePatternWeight W f else 0) =
      W.success i := by simpa using all_success W {i}
  calc
    _ = ((∑ f, failurePatternWeight W f) -
        ∑ f : Fin m → Bool, if f i = false then failurePatternWeight W f else 0) *
        (1 + 1 / W.success i) := by
      rw [← sum_sub_distrib, sum_mul]
      apply sum_congr rfl
      intro f _
      cases h : f i <;> simp [extra,h]
    _ = _ := by rw [hs, total_weight]; field_simp [(W.success_pos i).ne']; ring

private theorem odds_bound (W : Workflow m) (s : Finset (Fin m)) :
    (∑ i ∈ s, (1 / W.success i - W.success i)) ≤
      1 / (∏ i ∈ s, W.success i) - ∏ i ∈ s, W.success i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    refine (add_le_add le_rfl ih).trans ?_
    have hp := W.success_pos i
    have hq : 0 < ∏ i ∈ s, W.success i := prod_pos (fun i _ => W.success_pos i)
    have p := W.success_le_one i
    have q : (∏ i ∈ s, W.success i) ≤ 1 :=
      prod_le_one (fun i _ => (W.success_pos i).le) (fun i _ => W.success_le_one i)
    have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr q))
      (sub_nonneg.mpr (mul_le_one₀ p hq.le q))
    field_simp
    linarith

private theorem task_bound (W : Workflow m) (hnorm : ∀ i, W.verifyTime i = 1) (t : Task m) :
    (∑ i ∈ Icc t.start t.finish, meanBill W i) ≤ (5 / 4 : ℝ) * taskTime W t := by
  unfold meanBill
  rw [sum_comm]
  simp only [← mul_sum]
  cases e : t.ai with
  | false =>
    simp only [taskTime, e, Bool.false_eq_true, ↓reduceIte, t.manual_singleton e, Icc_self, sum_singleton]
    calc
      _ ≤ ∑ f, failurePatternWeight W f * W.manualTime t.finish :=
        sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (bill_bounds W f _).2 (weight_nn W f)
      _ ≤ _ := by rw [← sum_mul, total_weight]; linarith [W.manualTime_nonneg t.finish]
  | true =>
    let s := Icc t.start t.finish
    have interval : ∀ i ∈ s, ∀ j ∈ s, ∀ k, i ≤ k → k ≤ j → k ∈ s :=
      fun i hi j hj k ik kj => mem_Icc.mpr ⟨(mem_Icc.mp hi).1.trans ik, kj.trans (mem_Icc.mp hj).2⟩
    simp only [taskTime, e, ↓reduceIte, hnorm, chainSuccess]
    calc
      _ ≤ ∑ f, failurePatternWeight W f * (1 + ∑ i ∈ s, extra W f i) :=
        sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (ai_bill W f s interval) (weight_nn W f)
      _ = 1 + ∑ i ∈ s, (1 / W.success i - W.success i) := by
        simp only [mul_add, mul_one, mul_sum, sum_add_distrib, total_weight]
        rw [sum_comm]
        simp only [mean_extra]
      _ ≤ 1 + (1 / (∏ i ∈ s, W.success i) - ∏ i ∈ s, W.success i) := add_le_add le_rfl (odds_bound W s)
      _ ≤ (5 / 4 : ℝ) * (1 / (∏ i ∈ s, W.success i)) := by
        have h : 0 < ∏ i ∈ s, W.success i := prod_pos (fun i _ => W.success_pos i)
        field_simp
        nlinarith [sq_nonneg ((∏ i ∈ s, W.success i) - 1/2)]

private theorem consecutive_bound (W : Workflow m) (hnorm : ∀ i, W.verifyTime i = 1)
    {tasks : List (Task m)} (h : ConsecutiveTasks tasks) (a b : Fin m)
    (ha : tasks.head?.map Task.start = some a) (hb : tasks.getLast?.map Task.finish = some b) :
    a ≤ b ∧ (∑ i ∈ Icc a b, meanBill W i) ≤ (5 / 4 : ℝ) * shortRunCost W tasks := by
  induction h generalizing a with
  | single t =>
    simp at ha hb
    subst a b
    exact ⟨t.start_le_finish, by simpa [shortRunCost] using task_bound W hnorm t⟩
  | cons t u rest adj _ ih =>
    simp at ha
    subst a
    have e : (u :: rest).getLast?.map Task.finish = some b := by simpa using hb
    obtain ⟨hu, hcost⟩ := ih u.start rfl e
    have ht := t.start_le_finish
    have eq : Icc t.start b = Icc t.start t.finish ∪ Icc u.start b := by
      ext i; simp only [mem_union, mem_Icc]; omega
    have hd : Disjoint (Icc t.start t.finish) (Icc u.start b) := by
      apply disjoint_left.mpr
      intro i hi hj
      simp only [mem_Icc] at hi hj
      omega
    refine ⟨by omega, ?_⟩
    rw [eq, sum_union hd]
    have cost : shortRunCost W (t :: u :: rest) = taskTime W t + shortRunCost W (u :: rest) := by
      simp [shortRunCost]
    rw [cost, mul_add]
    exact add_le_add (task_bound W hnorm t) hcost

theorem solution {m : ℕ} (W : Workflow m)
    (hnorm : ∀ i, W.verifyTime i = 1) (OPT : ℝ) (hOPT : IsShortRunMinimum W OPT) :
    fragmentationIndex W ≤ (5 / 4 : ℝ) * OPT := by
  obtain ⟨tasks, ⟨h, ha, hb⟩, he⟩ := hOPT.1
  have hcost := (consecutive_bound W hnorm h W.first W.last ha hb).2
  have eq : Icc W.first W.last = univ := by
    ext i
    simp [Workflow.first, Workflow.last, Fin.le_def]
    <;> omega
  rw [eq, he] at hcost
  unfold meanBill at hcost
  rw [sum_comm] at hcost
  simp only [← mul_sum, ← realized_eq] at hcost
  exact hcost
