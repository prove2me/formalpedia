-- Prove2me | solution 1 for Noba2018.Periodic.PathRestart.pathwise_splice
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:46:47.798318+00:00
-- url     : https://prove2.me/submissions/02443558-65c5-4d51-a92a-ad346b54ea66

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic
import Definitions.hex_cb.hex_35.Def_Noba2018_Periodic_PathRestart
open MeasureTheory Set
open scoped NNReal ENNReal _root_.Classical
set_option autoImplicit false
noncomputable section

open Noba2018.Periodic.PathRestart

theorem solution (X : ℝ≥0 → ℝ) (T : ℕ → ℝ≥0) (ht : StrictMono T) (hdiv : Filter.Tendsto T Filter.atTop Filter.atTop)
    (q x b : ℝ) :
    let s := T 0
    let y := x + X s
    let X' := fun t => X (s+t)-X s
    let T' := fun n => T (n+1)-s
    (pathBarrierEarned X T q x b 0 =
      if ∀ t < s, 0 ≤ x+X t then ENNReal.ofReal (Real.exp (-q*(s : ℝ))*max 0 (y-b)) else 0) ∧
    ∀ n : ℕ, pathBarrierEarned X T q x b (n+1) =
      if ∀ t < s, 0 ≤ x+X t then ENNReal.ofReal (Real.exp (-q*(s : ℝ)))*
        pathBarrierEarned X' T' q (min b y) b n else 0 := by
  classical
  let s := T 0
  let y := x+X s
  let d := max 0 (y-b)
  let X' (t : ℝ≥0) := X (s+t)-X s
  let T' (n : ℕ) := T (n+1)-s
  let x' := min b y
  have hxy : x' + d = y := by
    rcases le_total b y with h|h
    · simp [x',d,min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
    · simp [x',d,min_eq_right h,max_eq_left (sub_nonpos.mpr h)]
  have he (n : ℕ) : s+T' n = T (n+1) := by
    dsimp [s,T']
    exact add_tsub_cancel_of_le (ht.monotone (Nat.zero_le _))
  have hrec (n : ℕ) : pathBarrierRecord X T x b (n+1) = d+pathBarrierRecord X' T' x' b n := by
    induction n with
    | zero => simp [pathBarrierRecord,d,y,s]
    | succ n ih =>
      change max (pathBarrierRecord X T x b (n+1)) (x+X (T (n+1))-b) =
        d+max (pathBarrierRecord X' T' x' b n) (x'+X' (T' n)-b)
      rw [ih,add_max]
      congr 1
      dsimp [X']
      rw [he]
      dsimp only [y] at hxy
      linarith
  have hPay0 : pathBarrierPayment X T x b 0 = d := by simp [pathBarrierPayment,pathBarrierRecord,d,y,s]
  have hPay (n : ℕ) : pathBarrierPayment X T x b (n+1) = pathBarrierPayment X' T' x' b n := by
    unfold pathBarrierPayment
    rw [hrec (n+1),hrec n]
    ring
  have hpre (u : ℝ≥0) (hu : u < s) : pathBarrierSurplus X T x b u = x+X u := by
    unfold pathBarrierSurplus
    have H (i : ℕ) : ¬ T i ≤ u := not_le_of_gt (hu.trans_le (ht.monotone (Nat.zero_le i)))
    simp only [if_neg (H _),tsum_zero,sub_zero]
  have hpost (u : ℝ≥0) : pathBarrierSurplus X T x b (s+u) = pathBarrierSurplus X' T' x' b u := by
    let f (n : ℕ) := if T n ≤ s+u then pathBarrierPayment X T x b n else 0
    have hfin : Summable f := by
      obtain ⟨k,hk⟩ := ((Filter.tendsto_atTop.1 hdiv (s+u+1)).exists)
      refine summable_of_ne_finset_zero (s := Finset.range k) ?_
      intro n hn
      have hkn := Nat.le_of_not_lt (mt Finset.mem_range.mpr hn)
      have this : s+u < T n := (lt_add_of_pos_right _ zero_lt_one).trans_le
        (hk.trans (ht.monotone hkn))
      simp [f,not_le_of_gt this]
    have hsplit : (∑' n, f n) = d+(∑' n, if T' n ≤ u then pathBarrierPayment X' T' x' b n else 0) := by
      rw [hfin.tsum_eq_zero_add]
      have h₀ : f 0 = d := by
        change (if s ≤ s+u then pathBarrierPayment X T x b 0 else 0) = d
        rw [if_pos (le_self_add),hPay0]
      rw [h₀]
      congr 1
      apply tsum_congr
      intro n
      simp only [f,hPay,← he n,add_le_add_iff_left]
    change x+X (s+u)-(∑' n, f n) = _
    rw [hsplit]
    unfold pathBarrierSurplus
    dsimp only [X',y] at *
    linarith
  have hs (n : ℕ) : (∀ t < T (n+1), 0 ≤ pathBarrierSurplus X T x b t) ↔
      (∀ t < s, 0 ≤ x+X t) ∧ (∀ t < T' n, 0 ≤ pathBarrierSurplus X' T' x' b t) := by
    constructor
    · intro H
      refine ⟨fun t ht' => ?_,fun t ht' => ?_⟩
      · rw [← hpre t ht']
        exact H t (ht'.trans_le (ht.monotone (Nat.zero_le _)))
      · rw [← hpost]
        exact H _ ((add_lt_add_iff_left s).2 ht' |>.trans_eq (he n))
    · rintro ⟨h₁,h₂⟩ t ht'
      by_cases h : t < s
      · rw [hpre t h]
        exact h₁ t h
      · have ht₀ := le_of_not_gt h
        have h₃ : s+(t-s) = t := add_tsub_cancel_of_le ht₀
        rw [← h₃,hpost]
        apply h₂
        apply (add_lt_add_iff_left s).1
        rw [he,h₃]
        exact ht'
  change _ ∧ ∀ n, pathBarrierEarned X T q x b (n+1) =
    if ∀ t < s, 0 ≤ x+X t then ENNReal.ofReal (Real.exp (-q*(s : ℝ)))*pathBarrierEarned X' T' q x' b n else 0
  constructor
  · have H : (∀ t < T 0, 0 ≤ pathBarrierSurplus X T x b t) ↔ ∀ t < s, 0 ≤ x+X t := by
      exact ⟨fun h t ht => hpre t ht ▸ h t ht,fun h t ht => (hpre t ht).symm ▸ h t ht⟩
    simp [pathBarrierEarned,H,hPay0,d,y,s]
  · intro n
    have Hreal : (T (n+1) : ℝ) = (s:ℝ)+(T' n : ℝ) := by exact_mod_cast (he n).symm
    have Hexp : Real.exp (-q*(T (n+1) : ℝ)) =
        Real.exp (-q*(s : ℝ))*Real.exp (-q*(T' n : ℝ)) := by
      rw [Hreal,← Real.exp_add]
      congr 1
      ring
    simp only [pathBarrierEarned,hs,hPay,Hexp]
    split_ifs with h₁ h₂ h₃ <;> try simp_all
    rw [mul_assoc,ENNReal.ofReal_mul (Real.exp_nonneg _)]
