-- Prove2me | solution 1 for GrothendieckLB.Supplement.cq_initial_hermite_transform_moment_0
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:39:48.613979+00:00
-- url     : https://prove2.me/submissions/9f8eadb4-996a-4d25-892d-9baab772120f

import Definitions.hex_55.hex_84.Def_GrothendieckLB_Supplement_cqReplayMoments

open GrothendieckLB.Supplement
open GrothendieckLB.Supplement.CQHeadArithmetic
open GrothendieckLB.Supplement.CQHeadCertificate

set_option maxHeartbeats 85000000
set_option maxRecDepth 80000


set_option Elab.async false
set_option synthInstance.maxSize 3000
private abbrev LeftData := ℕ × ℤ × ℤ
private abbrev RightData := ℕ × ℕ × ℕ
private def leftOne (j : ℕ) : LeftData :=
  let x := (raw (2*j)).e0
  (fac (2*j),x.lo,x.hi)
private def rightOne (j : ℕ) : RightData := (j%2,dfac (2*j-1),fac (2*j))
private def lefts : List LeftData := eval% (List.range 377).map leftOne
private def rights : List RightData := eval% (List.range 377).map rightOne
private def data (l : LeftData) : Interval := ⟨l.2.1,l.2.2⟩
private def factor (u : ℕ) (l : LeftData) (r : RightData) : ℤ :=
  let v := r.2.1 * (u / (l.1 * r.2.2))
  if r.1=0 then (v:ℤ) else -((v:ℤ))

private def sumzip (u : ℕ) : List LeftData → List RightData → Interval
  | l::ls, r::rs => addInterval (scaleInterval (factor u l r) (data l)) (sumzip u ls rs)
  | _, _ => zeroInterval

private theorem project_sum (f : ℕ → MomentCombination) (n : ℕ) :
    (sumCombinations f n).e0 = sumIntervals (fun j => (f j).e0) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumCombinations, sumIntervals]; exact congrArg (fun x => addInterval x (f n).e0) ih


private theorem parity_formula (n : ℕ) : (-1:ℤ)^n = if n%2=0 then 1 else -1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Int.pow_succ, ih]
    split <;> split <;> omega

private theorem factor_correct (n j : ℕ) :
    hc (2*n) (2*j) = factor (fac (2*n)) (leftOne j) (rightOne (n-j)) := by
  unfold hc factor leftOne rightOne
  simp only [if_pos (show (2*n+2*j)%2 = 0 by omega),
    show 2*n-2*j = 2*(n-j) by omega,
    show 2*(n-j)/2 = n-j by omega, parity_formula, Int.natCast_mul]
  split <;> simp only [Int.one_mul, Int.neg_mul]

private theorem add_zero_left_mc (x : Interval) : addInterval zeroInterval x = x := by
  simp only [zeroInterval, addInterval, Int.zero_add]
private theorem add_zero_right_mc (x : Interval) : addInterval x zeroInterval = x := by
  simp only [zeroInterval, addInterval, Int.add_zero]
private theorem assoc_mc (x y z : Interval) : addInterval (addInterval x y) z =
    addInterval x (addInterval y z) := by
  simp only [addInterval, Int.add_assoc]

private theorem step_mc (f : ℕ → Interval) (m : ℕ) :
    sumIntervals f (m+1) = addInterval (sumIntervals f m) (f m) := rfl

private theorem sum_shift (f : ℕ → Interval) (m : ℕ) :
    sumIntervals f (m+1) =
      addInterval (f 0) (sumIntervals (fun j => f (j+1)) m) := by
  induction m with
  | zero => rw [sumIntervals, sumIntervals, sumIntervals, add_zero_left_mc, add_zero_right_mc]
  | succ m ih => rw [sumIntervals, ih, step_mc (fun j => f (j+1)) m, assoc_mc]

private theorem sum_evens (f : ℕ → Interval)
    (h : ∀ j, f (2*j+1) = zeroInterval) (m : ℕ) :
    sumIntervals f (2*m+1) = sumIntervals (fun j => f (2*j)) (m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega, sumIntervals, sumIntervals,
      ih, h, add_zero_right_mc, step_mc (fun j => f (2*j)) (m+1),
      show 2*m+1+1 = 2*(m+1) by omega]

private theorem zip_correct (u : ℕ) (m : ℕ) (ls : List LeftData) (rs : List RightData)
    (f : ℕ → Interval) (hlen : rs.length = m)
    (hf : ∀ i, i < m → ∃ l r, ls[i]? = some l ∧ rs[i]? = some r ∧
      scaleInterval (factor u l r) (data l) = f i) :
    sumzip u ls rs = sumIntervals f m := by
  induction m generalizing ls rs f with
  | zero =>
    have h : rs = [] := List.length_eq_zero_iff.mp hlen
    subst rs
    cases ls <;> rfl
  | succ m ih =>
    obtain ⟨l, r, hl, hr, he⟩ := hf 0 (by omega)
    cases ls with
    | nil => simp at hl
    | cons a as =>
      cases rs with
      | nil => simp at hr
      | cons b bs =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hl hr
        subst l; subst r
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        rw [sumzip, he, sum_shift, ih as bs (fun j => f (j+1)) hlen]
        intro i hi
        simpa only [List.getElem?_cons_succ] using hf (i+1) (by omega)

private theorem recover (n : ℕ) (hn : n < 377)
    (ha : ∀ k, k < 377 → lefts[k]? = some (leftOne k) ∧ rights[k]? = some (rightOne k))
    (hb : (first (2*n)).e0 = sumzip (fac (2*n)) lefts (rights.take (n+1)).reverse) :
    (first (2*n)).e0 = sumIntervals (fun j => scaleInterval (hc (2*n) j) (raw j).e0) (2*n+1) := by
  let f (j : ℕ) := scaleInterval (hc (2*n) j) (raw j).e0
  have hodd (j : ℕ) : f (2*j+1) = zeroInterval := by
    unfold f hc
    rw [if_neg (show ¬ (2*n+(2*j+1))%2=0 by omega)]
    rfl
  have hrl : (rights.take (n+1)).length = n+1 := by
    rw [List.length_take]
    exact Nat.min_eq_left (List.getElem?_eq_some_iff.mp (ha n hn).2).choose
  change (first (2*n)).e0 = sumIntervals f (2*n+1)
  rw [hb, sum_evens f hodd]
  apply zip_correct
  · rw [List.length_reverse, hrl]
  · intro j hj
    refine ⟨leftOne j, rightOne (n-j), (ha j (by omega)).1, ?_, ?_⟩
    · rw [List.getElem?_reverse' (j := n-j) (by omega), List.getElem?_take_of_lt (by omega)]
      exact (ha (n-j) (by omega)).2
    · unfold f
      rw [factor_correct]
      rfl

namespace DataCheck
private def checkOne (n : ℕ) : Bool :=
  decide (lefts[n]? = some (leftOne n) ∧ rights[n]? = some (rightOne n))

private theorem chunk (a n : ℕ)
    (h : (List.range n).all (fun j => checkOne (j+a)) = true) :
    ∀ i, a ≤ i → i < a+n → checkOne i = true := by
  intro i hi hu
  have h' := List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  change checkOne (i-a+a) = true at h'
  rw [Nat.sub_add_cancel hi] at h'
  exact h'

private theorem sec0 : ∀ i, 0 ≤ i → i < 32 → checkOne i = true :=
  chunk 0 32 (by decide +kernel)

private theorem sec32 : ∀ i, 32 ≤ i → i < 64 → checkOne i = true :=
  chunk 32 32 (by decide +kernel)

private theorem sec64 : ∀ i, 64 ≤ i → i < 96 → checkOne i = true :=
  chunk 64 32 (by decide +kernel)

private theorem sec96 : ∀ i, 96 ≤ i → i < 128 → checkOne i = true :=
  chunk 96 32 (by decide +kernel)

private theorem sec128 : ∀ i, 128 ≤ i → i < 160 → checkOne i = true :=
  chunk 128 32 (by decide +kernel)

private theorem sec160 : ∀ i, 160 ≤ i → i < 192 → checkOne i = true :=
  chunk 160 32 (by decide +kernel)

private theorem sec192 : ∀ i, 192 ≤ i → i < 224 → checkOne i = true :=
  chunk 192 32 (by decide +kernel)

private theorem sec224 : ∀ i, 224 ≤ i → i < 256 → checkOne i = true :=
  chunk 224 32 (by decide +kernel)

private theorem sec256 : ∀ i, 256 ≤ i → i < 288 → checkOne i = true :=
  chunk 256 32 (by decide +kernel)

private theorem sec288 : ∀ i, 288 ≤ i → i < 320 → checkOne i = true :=
  chunk 288 32 (by decide +kernel)

private theorem sec320 : ∀ i, 320 ≤ i → i < 352 → checkOne i = true :=
  chunk 320 32 (by decide +kernel)

private theorem sec352 : ∀ i, 352 ≤ i → i < 377 → checkOne i = true :=
  chunk 352 25 (by decide +kernel)

private theorem allChecked : ∀ i, 0 ≤ i → i < 377 → checkOne i = true := by
  intro i hl hu
  by_cases h0 : i < 32
  · exact sec0 i (by omega) h0
  by_cases h32 : i < 64
  · exact sec32 i (by omega) h32
  by_cases h64 : i < 96
  · exact sec64 i (by omega) h64
  by_cases h96 : i < 128
  · exact sec96 i (by omega) h96
  by_cases h128 : i < 160
  · exact sec128 i (by omega) h128
  by_cases h160 : i < 192
  · exact sec160 i (by omega) h160
  by_cases h192 : i < 224
  · exact sec192 i (by omega) h192
  by_cases h224 : i < 256
  · exact sec224 i (by omega) h224
  by_cases h256 : i < 288
  · exact sec256 i (by omega) h256
  by_cases h288 : i < 320
  · exact sec288 i (by omega) h288
  by_cases h320 : i < 352
  · exact sec320 i (by omega) h320
  exact sec352 i (by omega) hu
end DataCheck

namespace ValueCheck
private def checkOne (n : ℕ) : Bool :=
  decide ((first (2*n)).e0 = sumzip (fac (2*n)) lefts (rights.take (n+1)).reverse)

private theorem chunk (a n : ℕ)
    (h : (List.range n).all (fun j => checkOne (j+a)) = true) :
    ∀ i, a ≤ i → i < a+n → checkOne i = true := by
  intro i hi hu
  have h' := List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  change checkOne (i-a+a) = true at h'
  rw [Nat.sub_add_cancel hi] at h'
  exact h'

private theorem sec0 : ∀ i, 0 ≤ i → i < 16 → checkOne i = true :=
  chunk 0 16 (by decide +kernel)

private theorem sec16 : ∀ i, 16 ≤ i → i < 32 → checkOne i = true :=
  chunk 16 16 (by decide +kernel)

private theorem sec32 : ∀ i, 32 ≤ i → i < 48 → checkOne i = true :=
  chunk 32 16 (by decide +kernel)

private theorem sec48 : ∀ i, 48 ≤ i → i < 64 → checkOne i = true :=
  chunk 48 16 (by decide +kernel)

private theorem sec64 : ∀ i, 64 ≤ i → i < 80 → checkOne i = true :=
  chunk 64 16 (by decide +kernel)

private theorem sec80 : ∀ i, 80 ≤ i → i < 96 → checkOne i = true :=
  chunk 80 16 (by decide +kernel)

private theorem sec96 : ∀ i, 96 ≤ i → i < 112 → checkOne i = true :=
  chunk 96 16 (by decide +kernel)

private theorem sec112 : ∀ i, 112 ≤ i → i < 128 → checkOne i = true :=
  chunk 112 16 (by decide +kernel)

private theorem sec128 : ∀ i, 128 ≤ i → i < 144 → checkOne i = true :=
  chunk 128 16 (by decide +kernel)

private theorem sec144 : ∀ i, 144 ≤ i → i < 160 → checkOne i = true :=
  chunk 144 16 (by decide +kernel)

private theorem sec160 : ∀ i, 160 ≤ i → i < 176 → checkOne i = true :=
  chunk 160 16 (by decide +kernel)

private theorem sec176 : ∀ i, 176 ≤ i → i < 192 → checkOne i = true :=
  chunk 176 16 (by decide +kernel)

private theorem sec192 : ∀ i, 192 ≤ i → i < 208 → checkOne i = true :=
  chunk 192 16 (by decide +kernel)

private theorem sec208 : ∀ i, 208 ≤ i → i < 224 → checkOne i = true :=
  chunk 208 16 (by decide +kernel)

private theorem sec224 : ∀ i, 224 ≤ i → i < 240 → checkOne i = true :=
  chunk 224 16 (by decide +kernel)

private theorem sec240 : ∀ i, 240 ≤ i → i < 256 → checkOne i = true :=
  chunk 240 16 (by decide +kernel)

private theorem sec256 : ∀ i, 256 ≤ i → i < 272 → checkOne i = true :=
  chunk 256 16 (by decide +kernel)

private theorem sec272 : ∀ i, 272 ≤ i → i < 288 → checkOne i = true :=
  chunk 272 16 (by decide +kernel)

private theorem sec288 : ∀ i, 288 ≤ i → i < 304 → checkOne i = true :=
  chunk 288 16 (by decide +kernel)

private theorem sec304 : ∀ i, 304 ≤ i → i < 320 → checkOne i = true :=
  chunk 304 16 (by decide +kernel)

private theorem sec320 : ∀ i, 320 ≤ i → i < 336 → checkOne i = true :=
  chunk 320 16 (by decide +kernel)

private theorem sec336 : ∀ i, 336 ≤ i → i < 352 → checkOne i = true :=
  chunk 336 16 (by decide +kernel)

private theorem sec352 : ∀ i, 352 ≤ i → i < 368 → checkOne i = true :=
  chunk 352 16 (by decide +kernel)

private theorem sec368 : ∀ i, 368 ≤ i → i < 377 → checkOne i = true :=
  chunk 368 9 (by decide +kernel)

private theorem allChecked : ∀ i, 0 ≤ i → i < 377 → checkOne i = true := by
  intro i hl hu
  by_cases h0 : i < 16
  · exact sec0 i (by omega) h0
  by_cases h16 : i < 32
  · exact sec16 i (by omega) h16
  by_cases h32 : i < 48
  · exact sec32 i (by omega) h32
  by_cases h48 : i < 64
  · exact sec48 i (by omega) h48
  by_cases h64 : i < 80
  · exact sec64 i (by omega) h64
  by_cases h80 : i < 96
  · exact sec80 i (by omega) h80
  by_cases h96 : i < 112
  · exact sec96 i (by omega) h96
  by_cases h112 : i < 128
  · exact sec112 i (by omega) h112
  by_cases h128 : i < 144
  · exact sec128 i (by omega) h128
  by_cases h144 : i < 160
  · exact sec144 i (by omega) h144
  by_cases h160 : i < 176
  · exact sec160 i (by omega) h160
  by_cases h176 : i < 192
  · exact sec176 i (by omega) h176
  by_cases h192 : i < 208
  · exact sec192 i (by omega) h192
  by_cases h208 : i < 224
  · exact sec208 i (by omega) h208
  by_cases h224 : i < 240
  · exact sec224 i (by omega) h224
  by_cases h240 : i < 256
  · exact sec240 i (by omega) h240
  by_cases h256 : i < 272
  · exact sec256 i (by omega) h256
  by_cases h272 : i < 288
  · exact sec272 i (by omega) h272
  by_cases h288 : i < 304
  · exact sec288 i (by omega) h288
  by_cases h304 : i < 320
  · exact sec304 i (by omega) h304
  by_cases h320 : i < 336
  · exact sec320 i (by omega) h320
  by_cases h336 : i < 352
  · exact sec336 i (by omega) h336
  by_cases h352 : i < 368
  · exact sec352 i (by omega) h352
  exact sec368 i (by omega) hu
end ValueCheck

open GrothendieckLB.Supplement

theorem solution :
    ∀ n < 377, (first (2*n)).e0 =
      (sumCombinations (fun j => scaleCombination (hc (2*n) j) (raw j)) (2*n+1)).e0 := by
  intro n hn
  rw [project_sum]
  have ht (j : ℕ) (hj : j < 377) := of_decide_eq_true (DataCheck.allChecked j (Nat.zero_le _) hj)
  have hz := of_decide_eq_true (ValueCheck.allChecked n (Nat.zero_le _) hn)
  exact recover n hn ht hz
