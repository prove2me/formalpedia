-- Prove2me | solution 1 for OnlineSteinitz.Reduction.local_repair_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:45:56.498086+00:00
-- url     : https://prove2.me/submissions/a71c2802-0a4a-40d0-b603-7c1aacf46424

import Definitions.hex_5c.hex_a3.Def_OnlineSteinitz_Reduction_Analysis

open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OnlineSteinitz.Reduction.RepairAux
open OnlineSteinitz.Reduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma repair_snoc (m : ℕ) (xs : ProposalHistory E) (e : E × Bool) :
    repair m (xs ++ [e]) = repair m xs ++ [⟨e.1, e.2, quotaSign m (repair m xs) e.2⟩] := by
  unfold repair; rw [List.foldl_append]; rfl

lemma repair_length (m : ℕ) (xs : ProposalHistory E) : (repair m xs).length = xs.length := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs e ih => rw [repair_snoc]; simp [ih]

lemma repair_prop (m : ℕ) (xs : ProposalHistory E) : proposedHistory (repair m xs) = xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs e ih =>
    rw [repair_snoc]; unfold proposedHistory at *; simp [ih]

def AL (h : List (Visit E)) : E := ((h.filter Visit.actual).map Visit.vector).sum
def PL (h : List (Visit E)) : E := ((h.filter Visit.proposed).map Visit.vector).sum
def pc (h : List (Visit E)) : ℕ := (h.filter Visit.proposed).length

lemma lc_snoc (h : List (Visit E)) (v : Visit E) :
    leftCount (h ++ [v]) = leftCount h + if v.actual then 1 else 0 := by
  unfold leftCount; cases hv : v.actual <;> simp [List.filter_append, List.filter_cons, hv]

lemma pc_snoc (h : List (Visit E)) (v : Visit E) :
    pc (h ++ [v]) = pc h + if v.proposed then 1 else 0 := by
  unfold pc; cases hv : v.proposed <;> simp [List.filter_append, List.filter_cons, hv]

lemma AL_snoc (h : List (Visit E)) (v : Visit E) :
    AL (h ++ [v]) = AL h + if v.actual then v.vector else 0 := by
  unfold AL; cases hv : v.actual <;> simp [List.filter_append, List.filter_cons, hv]

lemma PL_snoc (h : List (Visit E)) (v : Visit E) :
    PL (h ++ [v]) = PL h + if v.proposed then v.vector else 0 := by
  unfold PL; cases hv : v.proposed <;> simp [List.filter_append, List.filter_cons, hv]

lemma lc_le (h : List (Visit E)) : leftCount h ≤ h.length := List.length_filter_le _ _
lemma pc_le (h : List (Visit E)) : pc h ≤ h.length := List.length_filter_le _ _

def Inv (m : ℕ) (h : List (Visit E)) : Prop :=
  (leftCount h < leftSize m ∧ h.length - leftCount h < rightSize m ∧ AL h - PL h = 0 ∧
      pc h = leftCount h) ∨
    (leftCount h = leftSize m ∧ leftCount h ≤ pc h ∧
      ‖AL h - PL h‖ ≤ (pc h : ℝ) - leftCount h) ∨
    (h.length - leftCount h = rightSize m ∧ pc h ≤ leftCount h ∧
      ‖AL h - PL h‖ ≤ (leftCount h : ℝ) - pc h)

lemma inv_repair (m : ℕ) (xs : ProposalHistory E) (hx : ∀ e ∈ xs, ‖e.1‖ ≤ 1)
    (hlen : xs.length ≤ m) : Inv m (repair m xs) := by
  induction xs using List.reverseRecOn with
  | nil =>
    have hs : leftSize m + rightSize m = m := by unfold leftSize rightSize; omega
    have e0 : repair m ([] : ProposalHistory E) = [] := rfl
    rw [e0]; unfold Inv
    simp only [leftCount, pc, AL, PL, List.filter_nil, List.length_nil, List.map_nil,
      List.sum_nil, sub_self, norm_zero, Nat.cast_zero, le_refl, and_true, true_and]
    by_cases h1 : leftSize m = 0
    · right; left; omega
    by_cases h2 : rightSize m = 0
    · right; right; omega
    left; omega
  | append_singleton xs e ih =>
    simp only [List.length_append, List.length_singleton] at hlen
    have hxs : ∀ e ∈ xs, ‖e.1‖ ≤ 1 := fun e he => hx e (List.mem_append_left _ he)
    have hxe : ‖e.1‖ ≤ 1 := hx e (by simp)
    have IH := ih hxs (by omega)
    set h := repair m xs with hh
    have hn : h.length = xs.length := repair_length m xs
    have hs : leftSize m + rightSize m = m := by unfold leftSize rightSize; omega
    have hlc := lc_le h
    have hpc := pc_le h
    rw [repair_snoc, ← hh]
    obtain ⟨x, b⟩ := e
    simp only at hxe ⊢
    unfold Inv at IH ⊢
    rw [lc_snoc, pc_snoc, AL_snoc, PL_snoc]
    simp only [List.length_append, List.length_singleton]
    rcases IH with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have hq : quotaSign m h b = b := by
        unfold quotaSign; rw [if_neg (by omega), if_neg (by omega)]
      rw [hq]
      cases b
      · simp only [Bool.false_eq_true, if_false, add_zero]
        rw [h3, norm_zero]
        rcases (show (leftCount h < leftSize m ∧ h.length + 1 - leftCount h < rightSize m) ∨
            h.length + 1 - leftCount h = rightSize m by omega) with hc | hc
        · left; exact ⟨hc.1, hc.2, rfl, h4⟩
        · right; right; refine ⟨hc, by omega, ?_⟩; rw [h4]; simp
      · simp only [if_true]
        have e1 : AL h + x - (PL h + x) = 0 := by rw [← h3]; abel
        rw [e1, norm_zero]
        rcases (show (leftCount h + 1 < leftSize m ∧ h.length + 1 - (leftCount h + 1) < rightSize m) ∨
            leftCount h + 1 = leftSize m by omega) with hc | hc
        · left; refine ⟨hc.1, by omega, rfl, by omega⟩
        · right; left; refine ⟨hc, by omega, ?_⟩; rw [h4]; simp
    · have hq : quotaSign m h b = false := by
        unfold quotaSign; rw [if_pos h1]
      rw [hq]
      right; left
      cases b
      · simp only [Bool.false_eq_true, if_false, add_zero]
        exact ⟨h1, h2, h3⟩
      · simp only [if_true, Bool.false_eq_true, if_false, add_zero]
        refine ⟨h1, by omega, ?_⟩
        have e1 : AL h - (PL h + x) = (AL h - PL h) - x := by abel
        rw [e1]
        push_cast
        linarith [norm_sub_le (AL h - PL h) x]
    · have hne : leftCount h ≠ leftSize m := by omega
      have hq : quotaSign m h b = true := by
        unfold quotaSign; rw [if_neg hne, if_pos h1]
      rw [hq]
      right; right
      cases b
      · simp only [Bool.false_eq_true, if_false, add_zero, if_true]
        refine ⟨by omega, by omega, ?_⟩
        have e1 : AL h + x - PL h = (AL h - PL h) + x := by abel
        rw [e1]
        push_cast
        linarith [norm_add_le (AL h - PL h) x]
      · simp only [if_true]
        refine ⟨by omega, by omega, ?_⟩
        have e1 : AL h + x - (PL h + x) = AL h - PL h := by abel
        rw [e1]
        push_cast
        linarith

lemma sv_eq (h : List (Visit E)) :
    signedVector (proposedHistory h) = (2:ℝ) • PL h - (h.map Visit.vector).sum := by
  induction h with
  | nil => simp [signedVector, proposedHistory, PL]
  | cons e t ih =>
    unfold signedVector proposedHistory PL at *
    simp only [List.map_map, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases he : e.proposed <;> simp [List.filter_cons, he, sign] <;> module

lemma sc_eq (h : List (Visit E)) :
    signedCount (proposedHistory h) = 2 * (pc h : ℝ) - h.length := by
  induction h with
  | nil => simp [signedCount, proposedHistory, pc]
  | cons e t ih =>
    unfold signedCount proposedHistory pc at *
    simp only [List.map_map, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases he : e.proposed <;> simp [List.filter_cons, he, sign] <;> ring

lemma cs_eq (h : List (Visit E)) (μ : E) :
    (h.map (fun e => sign e.proposed • (e.vector - μ))).sum =
      signedVector (proposedHistory h) - signedCount (proposedHistory h) • μ := by
  induction h with
  | nil => simp [signedCount, signedVector, proposedHistory]
  | cons e t ih =>
    unfold signedCount signedVector proposedHistory at *
    simp only [List.map_map, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [Function.comp, smul_sub, add_smul]
    abel

lemma tot_norm (h : List (Visit E)) (hx : ∀ e ∈ h, ‖e.vector‖ ≤ 1) :
    ‖(h.map Visit.vector).sum‖ ≤ h.length := by
  induction h with
  | nil => simp
  | cons e t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hx e (by simp)
    have h2 := ih (fun e' he' => hx e' (by simp [he']))
    push_cast
    linarith [norm_add_le e.vector (t.map Visit.vector).sum]

lemma odd_eq (m : ℕ) : (if Odd m then (1:ℝ) else 0) = 2 * (leftSize m : ℝ) - m := by
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hL : leftSize m = r := by unfold leftSize; omega
    rw [if_neg (Nat.not_odd_iff_even.2 ⟨r, hr⟩), hL, hr]; push_cast; ring
  · have hL : leftSize m = r + 1 := by unfold leftSize; omega
    rw [if_pos ⟨r, hr⟩, hL, hr]; push_cast; ring

end OnlineSteinitz.Reduction.RepairAux

namespace OnlineSteinitz.Reduction
open RepairAux

theorem local_repair_bound_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (props : ProposalHistory E) (hlen : props.length = m)
    (hx : ∀ e ∈ props, ‖e.1‖ ≤ 1) :
    leftCount (repair m props) = leftSize m ∧
      proposedHistory (repair m props) = props ∧
      ‖localError m (repair m props)‖ ≤
        (‖signedVector props‖ + |signedCount props|) / 2 + (if Odd m then 1 else 0) ∧
      ‖localError m (repair m props) - (1 / 2 : ℝ) • centeredSum (repair m props)‖ ≤
        |signedCount props| + 1 := by
  set h := repair m props with hh
  have hprop : proposedHistory h = props := repair_prop m props
  have hn : h.length = m := by rw [hh, repair_length, hlen]
  have hs : leftSize m + rightSize m = m := by unfold leftSize rightSize; omega
  have hinv := inv_repair m props hx (by omega)
  rw [← hh] at hinv
  have hlc := lc_le h
  have hpc := pc_le h
  -- final state
  have hfin : leftCount h = leftSize m ∧ ‖AL h - PL h‖ ≤ |(pc h : ℝ) - leftSize m| := by
    unfold RepairAux.Inv at hinv
    rcases hinv with ⟨h1, h2, -, -⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · omega
    · refine ⟨h1, ?_⟩; rw [← h1]; exact le_trans h3 (le_abs_self _)
    · have ha : leftCount h = leftSize m := by omega
      refine ⟨ha, ?_⟩; rw [← ha, abs_sub_comm]; exact le_trans h3 (le_abs_self _)
  refine ⟨hfin.1, hprop, ?_⟩
  -- vectors of h are unit
  have hvec : ∀ e ∈ h, ‖e.vector‖ ≤ 1 := by
    intro e he
    have : (e.vector, e.proposed) ∈ props := by
      rw [← hprop]; unfold proposedHistory; exact List.mem_map.2 ⟨e, he, rfl⟩
    exact hx _ this
  have htot := tot_norm h hvec
  rw [hn] at htot
  set tot := (h.map Visit.vector).sum with htotdef
  set D := AL h - PL h with hD
  set S := signedVector props with hS
  set q := signedCount props with hq
  set O : ℝ := 2 * (leftSize m : ℝ) - m with hO
  have hS' : S = (2:ℝ) • PL h - tot := by rw [hS, ← hprop, sv_eq]
  have hq' : q = 2 * (pc h : ℝ) - m := by rw [hq, ← hprop, sc_eq, hn]
  have hOv : O = 0 ∨ O = 1 := by
    rw [hO, ← odd_eq]; split_ifs <;> simp
  have hO0 : 0 ≤ O := by rcases hOv with h | h <;> rw [h] <;> norm_num
  have hO1 : O ≤ 1 := by rcases hOv with h | h <;> rw [h] <;> norm_num
  have hDq : ‖D‖ ≤ |q - O| / 2 := by
    have : q - O = 2 * ((pc h : ℝ) - leftSize m) := by rw [hq', hO]; ring
    rw [this, abs_mul]; norm_num
    exact hfin.2
  have hqO : |q - O| ≤ |q| + O := by
    calc |q - O| ≤ |q| + |O| := abs_sub _ _
      _ = |q| + O := by rw [abs_of_nonneg hO0]
  by_cases hm0 : m = 0
  · -- empty history
    have hnil : h = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hp0 : props = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hm0
    simp [hnil, hp0, localError, centeredSum, signedVector, signedCount]
    exact ⟨by positivity, by positivity⟩
  have hmpos : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hLE : localError m h = D + (1/2 : ℝ) • S + ((1/2 : ℝ) - (leftSize m : ℝ) / m) • tot := by
    unfold localError
    rw [hS', hD]
    unfold AL
    module
  refine ⟨?_, ?_⟩
  · rw [hLE, odd_eq, ← hO]
    have hc : |(1/2 : ℝ) - (leftSize m : ℝ) / m| * m = O / 2 := by
      have : ((1/2 : ℝ) - (leftSize m : ℝ) / m) * m = -(O/2) := by
        rw [hO]; field_simp; ring
      rw [show |(1/2 : ℝ) - (leftSize m : ℝ) / m| * (m:ℝ) = |((1/2 : ℝ) - (leftSize m : ℝ) / m) * m| by
        rw [abs_mul, abs_of_pos hmpos], this, abs_neg, abs_of_nonneg (by linarith)]
    have h1 := norm_add₃_le (E := E) (a := D) (b := (1/2 : ℝ) • S)
      (c := ((1/2 : ℝ) - (leftSize m : ℝ) / m) • tot)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h2 : |(1/2 : ℝ) - (leftSize m : ℝ) / m| * ‖tot‖ ≤ O / 2 := by
      rw [← hc]; exact mul_le_mul_of_nonneg_left htot (abs_nonneg _)
    have h3 : |(1/2:ℝ)| = 1/2 := by norm_num
    rw [h3] at h1
    linarith
  · have hcs : centeredSum h = S - q • ((1 / (m : ℝ)) • tot) := by
      unfold centeredSum localMean
      rw [cs_eq, hprop, hn]
    have hE2 : localError m h - (1/2 : ℝ) • centeredSum h =
        D + ((1/2 : ℝ) - (leftSize m : ℝ) / m + q / (2 * m)) • tot := by
      rw [hLE, hcs]
      rw [smul_smul]
      have : q / (2 * m) = (1/2 : ℝ) * (q * (1 / m)) := by field_simp
      rw [this]
      module
    rw [hE2]
    have hc : |(1/2 : ℝ) - (leftSize m : ℝ) / m + q / (2 * m)| * m = |q - O| / 2 := by
      have : ((1/2 : ℝ) - (leftSize m : ℝ) / m + q / (2 * m)) * m = (q - O) / 2 := by
        rw [hO]; field_simp; ring
      rw [show |(1/2 : ℝ) - (leftSize m : ℝ) / m + q / (2 * m)| * (m:ℝ) =
          |((1/2 : ℝ) - (leftSize m : ℝ) / m + q / (2 * m)) * m| by
        rw [abs_mul, abs_of_pos hmpos], this, abs_div, abs_two]
    have h1 := norm_add_le D (((1/2 : ℝ) - (leftSize m : ℝ) / m + q / (2 * m)) • tot)
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h2 : |(1/2 : ℝ) - (leftSize m : ℝ) / m + q / (2 * m)| * ‖tot‖ ≤ |q - O| / 2 := by
      rw [← hc]; exact mul_le_mul_of_nonneg_left htot (abs_nonneg _)
    linarith

end OnlineSteinitz.Reduction

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (props : OnlineSteinitz.Reduction.ProposalHistory E) (hlen : props.length = m)
    (hx : ∀ e ∈ props, ‖e.1‖ ≤ 1) :
    OnlineSteinitz.Reduction.leftCount (OnlineSteinitz.Reduction.repair m props) =
        OnlineSteinitz.Reduction.leftSize m ∧
      OnlineSteinitz.Reduction.proposedHistory (OnlineSteinitz.Reduction.repair m props) = props ∧
      ‖OnlineSteinitz.Reduction.localError m (OnlineSteinitz.Reduction.repair m props)‖ ≤
        (‖OnlineSteinitz.Reduction.signedVector props‖ +
          |OnlineSteinitz.Reduction.signedCount props|) / 2 + (if Odd m then 1 else 0) ∧
      ‖OnlineSteinitz.Reduction.localError m (OnlineSteinitz.Reduction.repair m props) -
          (1 / 2 : ℝ) • OnlineSteinitz.Reduction.centeredSum (OnlineSteinitz.Reduction.repair m props)‖ ≤
        |OnlineSteinitz.Reduction.signedCount props| + 1 :=
  OnlineSteinitz.Reduction.local_repair_bound_aux m props hlen hx
