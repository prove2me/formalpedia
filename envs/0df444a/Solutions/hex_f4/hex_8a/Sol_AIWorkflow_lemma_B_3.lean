-- Prove2me | solution 1 for AIWorkflow.lemma_B_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:57:37.425484+00:00
-- url     : https://prove2.me/submissions/eea04472-7336-461e-8621-0734eaf12bae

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
      by_cases h : i ∈ s <;> simp [g, h]
    _ = _ := by rw [← prod_filter]; simp

private theorem total_weight (W : Workflow m) :
    (∑ f, failurePatternWeight W f) = 1 := by simpa using all_success W ∅

private inductive Plan (W : Workflow m) : ℕ → ℝ → Prop where
  | done : Plan W m 0
  | cons (t : Task m) {c : ℝ} (p : Plan W (t.finish.val + 1) c) :
      Plan W t.start.val (taskTime W t + c)

private theorem plan_list {W : Workflow m} {k : ℕ} {c : ℝ} (p : Plan W k c) :
    (k = m ∧ c = 0) ∨ ∃ t : Task m, ∃ rest, t.start.val = k ∧ ConsecutiveTasks (t :: rest) ∧
      (t :: rest).getLast?.map Task.finish = some W.last ∧ shortRunCost W (t :: rest) = c := by
  induction p with
  | done => exact .inl ⟨rfl,rfl⟩
  | cons t _ ih =>
    right
    rcases ih with ⟨h,hc⟩ | ⟨u,rest,hu,hc,hl,he⟩
    · have ht : t.finish = W.last := Fin.ext (by simp [Workflow.last]; omega)
      exact ⟨t,[],rfl,.single t, by simp [ht], by simp [shortRunCost,hc]⟩
    · exact ⟨t,u :: rest,rfl,.cons t u rest hu.symm hc, by simpa using hl,
        by rw [← he]; simp [shortRunCost]⟩

private theorem time_nn (W : Workflow m) (t : Task m) : 0 ≤ taskTime W t := by
  unfold taskTime
  split
  · exact div_nonneg (W.verifyTime_pos _).le (prod_nonneg fun i _ => (W.success_pos i).le)
  · exact W.manualTime_nonneg _

private theorem plan_nn {W : Workflow m} {k : ℕ} {c : ℝ} (p : Plan W k c) : 0 ≤ c := by
  induction p with
  | done => exact le_rfl
  | cons t _ ih => exact add_nonneg (time_nn W t) ih

private theorem plan_ne (W : Workflow m) {k : ℕ} (hk : k ≤ m) : {c | Plan W k c}.Nonempty := by
  rcases hk.eq_or_lt with h|h
  · subst k; exact ⟨0,.done⟩
  let t : Task m := ⟨⟨k,h⟩, W.last, by simp [Workflow.last, Fin.le_def]; omega, true, by simp⟩
  have e : t.finish.val + 1 = m := by simp [t, Workflow.last]; omega
  exact ⟨_, .cons t (c := 0) (by rw [e]; exact .done)⟩

private noncomputable def price (W : Workflow m) (k : ℕ) := sInf {c | Plan W k c}

private theorem price_le {W : Workflow m} {k : ℕ} {c : ℝ} (p : Plan W k c) : price W k ≤ c :=
  csInf_le ⟨0, fun _ h => plan_nn h⟩ p

private theorem drop_one (W : Workflow m) (i : Fin m) : price W (i.val + 1) ≤ price W i.val := by
  apply le_csInf (plan_ne W i.isLt.le)
  intro c hc
  change Plan W i.val c at hc
  generalize he : i.val = k at hc
  cases hc with
  | done => omega
  | cons t tail =>
    rcases t.start_le_finish.eq_or_lt with h|h
    · rw [h]
      exact (price_le tail).trans (le_add_of_nonneg_left (time_nn W t))
    let j : Fin m := ⟨t.start.val + 1, by omega⟩
    have hj : j ≤ t.finish := Nat.succ_le_of_lt h
    let u : Task m := ⟨j, t.finish, hj, true, by simp⟩
    have ha : t.ai = true := by
      cases ht : t.ai
      · exact False.elim (h.ne (t.manual_singleton ht))
      · rfl
    have cmp : chainSuccess W t ≤ chainSuccess W u := by
      apply prod_le_prod_of_subset_of_le_one _ (fun i _ => (W.success_pos i).le)
        (fun i _ _ => W.success_le_one i)
      intro x hx
      obtain ⟨a,b⟩ := mem_Icc.mp hx
      exact mem_Icc.mpr ⟨le_trans (show t.start ≤ j from Nat.le_succ _) a, b⟩
    have ct : taskTime W u ≤ taskTime W t := by
      rw [taskTime, taskTime, if_pos ha, if_pos (show u.ai = true by rfl)]
      exact div_le_div_of_nonneg_left (W.verifyTime_pos _).le (prod_pos fun i _ => W.success_pos i) cmp
    exact (price_le (Plan.cons u tail)).trans (add_le_add ct le_rfl)

private noncomputable def coin (W : Workflow m) (i : Fin m) := price W i.val - price W (i.val + 1)

private theorem coins (W : Workflow m) (i j : Fin m) (h : i ≤ j) :
    (∑ k ∈ Icc i j, coin W k) = price W i.val - price W (j.val + 1) := by
  have e := Finset.sum_Icc_sub (show i.val ≤ j.val from h) (price W)
  rw [← Fin.map_valEmbedding_Icc i j, sum_map] at e
  simpa [coin, ← sum_neg_distrib] using congrArg Neg.neg e

private theorem coin_nn (W : Workflow m) (i : Fin m) : 0 ≤ coin W i := sub_nonneg.mpr (drop_one W i)

private theorem affordable (W : Workflow m) (t : Task m) :
    (∑ i ∈ Icc t.start t.finish, coin W i) ≤ taskTime W t := by
  rw [coins W _ _ t.start_le_finish, sub_le_comm]
  apply le_csInf (plan_ne W t.finish.isLt)
  intro c hc
  exact sub_le_iff_le_add'.mpr (price_le (Plan.cons t hc))

private theorem coin_ai (W : Workflow m) (hnorm : ∀ i, W.verifyTime i = 1)
    (i j : Fin m) (h : i ≤ j) :
    (∑ k ∈ Icc i j, coin W k) ≤ 1 / (∏ k ∈ Icc i j, W.success k) := by
  simpa [taskTime, chainSuccess, hnorm] using affordable W ⟨i,j,h,true,by simp⟩

private theorem coin_manual (W : Workflow m) (i : Fin m) : coin W i ≤ W.manualTime i := by
  simpa [taskTime] using affordable W ⟨i,i,le_rfl,false,fun _ => rfl⟩

private theorem covers (W : Workflow m) {OPT : ℝ} (h : IsShortRunMinimum W OPT) :
    OPT ≤ ∑ i, coin W i := by
  have hm := W.nonempty
  have eq : Icc W.first W.last = univ := by
    ext i
    simp [Workflow.first, Workflow.last, Fin.le_def]
    <;> omega
  rw [← eq, coins W _ _ (by simp [Workflow.first, Fin.le_def])]
  have hl : W.last.val + 1 = m := by simp [Workflow.last]; omega
  rw [hl]
  have hz : price W m ≤ 0 := price_le .done
  suffices OPT ≤ price W W.first.val by linarith
  apply le_csInf (plan_ne W W.first.isLt.le)
  intro c hc
  rcases plan_list hc with ⟨e,_⟩|⟨t,rest,ht,hc,he,hcost⟩
  · simp [Workflow.first] at e; omega
  rw [← hcost]
  exact h.2 _ ⟨hc, by simp [Fin.ext ht], he⟩

private def reject (W : Workflow m) (f : Fin m → Bool) (i : Fin m) :=
  ∃ j ≤ i, (∏ k ∈ Icc j i, W.success k) < 1/2 ∧ ∀ k ∈ Icc j i, f k = false

private noncomputable def paid (W : Workflow m) (f : Fin m → Bool) (i : Fin m) : ℝ :=
  if reject W f i then 0 else coin W i

private theorem paid_bounds (W : Workflow m) (f : Fin m → Bool) (i : Fin m) :
    0 ≤ paid W f i ∧ paid W f i ≤ coin W i := by
  unfold paid
  split <;> simp [coin_nn]

private theorem rejected_mass (W : Workflow m) (i : Fin m) :
    (∑ f, if reject W f i then failurePatternWeight W f else 0) ≤ 1 / 2 := by
  let s := univ.filter fun j => j ≤ i ∧ (∏ k ∈ Icc j i, W.success k) < 1 / 2
  by_cases h : s.Nonempty
  · let j := s.max' h
    obtain ⟨hj,hp⟩ := (mem_filter.mp (s.max'_mem h)).2
    refine le_trans ?_ hp.le
    rw [← all_success]
    apply sum_le_sum
    intro f _
    split
    next e =>
      obtain ⟨a,ha,hq,ok⟩ := e
      have haj : a ≤ j := le_max' _ _ (mem_filter.mpr ⟨mem_univ a, ha,hq⟩)
      exact le_of_eq (if_pos (show ∀ k ∈ Icc j i, f k = false from fun k hk =>
        ok k (mem_Icc.mpr ⟨haj.trans (mem_Icc.mp hk).1,(mem_Icc.mp hk).2⟩))).symm
    next => split <;> simp [weight_nn]
  · have none (f) : ¬ reject W f i := by
      rintro ⟨j,hj,hp,_⟩
      exact h ⟨j,mem_filter.mpr ⟨mem_univ j,hj,hp⟩⟩
    simp [none]

private theorem avg_paid (W : Workflow m) (i : Fin m) :
    coin W i / 2 ≤ ∑ f, failurePatternWeight W f * paid W f i := by
  calc
    _ ≤ ((∑ f, failurePatternWeight W f) -
        ∑ f, if reject W f i then failurePatternWeight W f else 0) * coin W i := by
      rw [total_weight]
      nlinarith [coin_nn W i, mul_le_mul_of_nonneg_right (rejected_mass W i) (coin_nn W i)]
    _ = _ := by
      rw [← sum_sub_distrib, sum_mul]
      apply sum_congr rfl
      intro f _
      by_cases h : reject W f i <;> simp [paid,h]

private theorem paid_block (W : Workflow m) (hnorm : ∀ i, W.verifyTime i = 1)
    (f : Fin m → Bool) (C : Finset (Fin m)) (hc : C ∈ runs f) :
    (∑ i ∈ C, paid W f i) ≤ 2 * min 1 (∑ i ∈ C, W.manualTime i) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  apply le_min
  · let s := C.filter fun i => ¬ reject W f i
    have eq : (∑ i ∈ C, paid W f i) = ∑ i ∈ s, coin W i := by
      unfold s
      rw [sum_filter]
      simp [paid]
    rw [eq, mul_one]
    obtain e|h := s.eq_empty_or_nonempty
    · simp [e]
    let i := s.min' h
    let j := s.max' h
    have ij : i ≤ j := min'_le _ _ (max'_mem _ h)
    have sub : s ⊆ Icc i j := fun k hk => mem_Icc.mpr ⟨min'_le _ _ hk, le_max' _ _ hk⟩
    refine (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => coin_nn W k)).trans
      ((coin_ai W hnorm i j ij).trans ?_)
    have hp : (1:ℝ)/2 ≤ ∏ k ∈ Icc i j, W.success k := by
      by_contra! hn
      obtain ⟨hj, ok⟩ := mem_filter.mp (max'_mem _ h)
      apply ok
      refine ⟨i, ij, hn, ?_⟩
      intro k hk
      have hC := (mem_filter.mp hc).2
      exact hC.2.2.1 k (hC.2.1 i k j (mem_filter.mp (min'_mem _ h)).1 hj
        (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)
    rw [div_le_iff₀ (by linarith)]
    linarith
  · rw [mul_sum]
    apply sum_le_sum
    intro i _
    linarith [(paid_bounds W f i).2, coin_manual W i, W.manualTime_nonneg i]

private theorem realized_lower (W : Workflow m) (hnorm : ∀ i, W.verifyTime i = 1)
    (f : Fin m → Bool) : (∑ i, paid W f i) ≤ 2 * realizedFragmentation W f := by
  change _ ≤ 2 * ((∑ i, if f i then min (W.manualTime i) (1 / W.success i) else 0) +
    ∑ C ∈ runs f, min 1 (∑ i ∈ C, W.manualTime i))
  rw [mul_add, mul_sum, mul_sum]
  have h : (∑ C ∈ runs f, ∑ i, if i ∈ C then paid W f i else 0) ≤
      ∑ C ∈ runs f, 2 * min 1 (∑ i ∈ C, W.manualTime i) := by
    apply sum_le_sum
    intro C hc
    rw [← sum_filter]
    simpa using paid_block W hnorm f C hc
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [sum_comm (s := runs f), ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have nn (C : Finset (Fin m)) (_ : C ∈ runs f) : (0:ℝ) ≤ if i ∈ C then paid W f i else 0 := by
    split <;> simp [(paid_bounds W f i).1]
  cases e : f i with
  | true =>
    rw [if_pos rfl]
    have hi : coin W i ≤ 1 / W.success i := by simpa using coin_ai W hnorm i i le_rfl
    have hi' := le_min (coin_manual W i) hi
    linarith [(paid_bounds W f i).2, coin_nn W i, sum_nonneg nn]
  | false =>
    have hi : i ∈ block f i := in_block.mpr (fun k hk => by rwa [show k = i by omega])
    simpa [hi] using single_le_sum nn (block_mem e)

private theorem lower (W : Workflow m) (hnorm : ∀ i, W.verifyTime i = 1)
    {OPT : ℝ} (hOPT : IsShortRunMinimum W OPT) :
    (1 / 4 : ℝ) * OPT ≤ fragmentationIndex W ∧ (1 / 8 : ℝ) * OPT ≤ fragmentationIndex W := by
  have h := sum_le_sum (s := univ) (fun i _ => avg_paid W i)
  rw [← sum_div, sum_comm] at h
  have h' : (∑ i, coin W i) / 2 ≤ 2 * fragmentationIndex W := by
    apply h.trans
    unfold fragmentationIndex
    rw [mul_sum]
    apply sum_le_sum
    intro f _
    rw [← mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (realized_lower W hnorm f) (weight_nn W f)
  have hn := sum_nonneg (s := univ) (fun i _ => coin_nn W i)
  constructor <;> linarith [covers W hOPT]
theorem solution {m : ℕ} (W : Workflow m)
    (hnorm : ∀ i, W.verifyTime i = 1) (OPT : ℝ) (hOPT : IsShortRunMinimum W OPT) :
    (1 / 8 : ℝ) * OPT ≤ fragmentationIndex W := by
  exact (lower W hnorm hOPT).2
