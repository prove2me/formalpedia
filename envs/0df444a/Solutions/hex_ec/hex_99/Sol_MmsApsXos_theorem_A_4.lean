-- Prove2me | solution 1 for MmsApsXos.theorem_A_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:44:44.504327+00:00
-- url     : https://prove2.me/submissions/4ecc0a88-3f54-4f9b-82f6-a6e6dc2b3b83

import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes
import Theorems.hex_5a.hex_5b.Thm_MmsApsXos_corollary_A_2
noncomputable section
open MmsApsXos Real
private lemma tangent {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    (x - a * log x) - (y - a * log y) ≤ (1 - a / x) * (x - y) := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have := mul_le_mul_of_nonneg_left h ha
  field_simp at this ⊢
  nlinarith

private def L (a e x : ℝ) := 3/(4*a)*(x-(e+a)*log x)
private def H (a e x : ℝ) := 1/(2*(1-3*a))*(x-(e+12*a-3)*log x)
private def dl (a e x : ℝ) := 3/(4*a)*(1-(e+a)/x)
private def dh (a e x : ℝ) := 1/(2*(1-3*a))*(1-(e+12*a-3)/x)
private def pot (a e b x : ℝ) := if x ≤ b then L a e x else L a e b + H a e x - H a e b
private lemma slope_cmp {a e x : ℝ} (ha : 3/11 ≤ a) (ha1 : a<1/3)
    (hx : 3*a+e ≤ x) (hx0 : 0<x) : dl a e x ≤ dh a e x := by
  have ha0 : 0<a := by linarith
  have hp : 0<1-3*a := by linarith
  unfold dl dh
  field_simp
  nlinarith [mul_nonneg (show 0≤11*a-3 by linarith) (sub_nonneg.mpr hx)]

private lemma pot_tan {a e b x y : ℝ} (ha : 3/11 ≤ a) (ha1 : a<1/3) (he : 0≤e)
    (hb : 3*a+e ≤ b) (hy : 0<y) (hyx : y ≤ x) :
    pot a e b x - pot a e b y ≤
      (if 3*a ≤ x-e then dh a e x else dl a e x)*(x-y) := by
  have ha0 : 0<a := by linarith
  have hp : 0<1-3*a := by linarith
  have hx := hy.trans_le hyx
  have hlt {z w : ℝ} (hz : 0<z) (hw : 0<w) : L a e z - L a e w ≤ dl a e z*(z-w) := by
    unfold L dl
    nlinarith [mul_le_mul_of_nonneg_left (tangent (show 0 ≤ e+a by linarith) hz hw)
      (by positivity : 0 ≤ 3/(4*a))]
  have hht {z w : ℝ} (hz : 0<z) (hw : 0<w) : H a e z - H a e w ≤ dh a e z*(z-w) := by
    unfold H dh
    nlinarith [mul_le_mul_of_nonneg_left (tangent (show 0 ≤ e+12*a-3 by linarith) hz hw)
      (by positivity : 0 ≤ 1/(2*(1-3*a)))]
  by_cases hxb : x ≤ b
  · simp only [pot,if_pos hxb,if_pos (hyx.trans hxb)]
    split
    next h => exact (hlt hx hy).trans (mul_le_mul_of_nonneg_right (slope_cmp ha ha1 (by linarith) hx) (sub_nonneg.mpr hyx))
    next => exact hlt hx hy
  · have hh : 3*a ≤ x-e := by linarith
    simp only [pot,if_neg hxb,if_pos hh]
    split
    next hyb =>
      have hb0 : 0<b := by linarith
      have hmono : dh a e b ≤ dh a e x := by
        apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 1/(2*(1-3*a)))
        have := div_le_div_of_nonneg_left (show 0≤e+12*a-3 by linarith) hb0 (le_of_not_ge hxb)
        linarith
      have := mul_le_mul_of_nonneg_right ((slope_cmp ha ha1 hb hb0).trans hmono) (sub_nonneg.mpr hyb)
      linarith [hlt hb0 hy,hht hx hb0]
    next => linarith [hht hx hy]

private lemma fbar {a e b r β : ℝ} {n k : ℕ} (ha : 3/11 ≤ a) (ha1 : a<1/3)
    (he : 0≤e) (hr : a+e < r) (hrβ : r≤β) (hb : 3*a+e ≤ b) (hn : 0<n)
    (ht : (k:ℝ)/n ≤ pot a e b β - pot a e b r) : r ≤ gammaF a n β e k := by
  have ha0 : 0<a := by linarith
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hr0 : 0<r := by linarith
  have hp : 0<1-3*a := by linarith
  have hi (j : ℕ) (hj : j+1 ≤ k) :
      r ≤ gammaF a n β e (j+1) ∧
      pot a e b β - pot a e b (gammaF a n β e (j+1)) ≤ (j:ℝ)/n := by
    induction j with
    | zero => simpa [gammaF] using hrβ
    | succ j ih =>
      obtain ⟨hx,hL⟩ := ih (by omega)
      let x := gammaF a n β e (j+1)
      let y := gammaF a n β e (j+2)
      let g := if 3*a ≤ x-e then dh a e x else dl a e x
      have hx0 : 0<x := hr0.trans_le hx
      have hlow : 0<x-e-a := by dsimp only [x]; linarith
      have hstep : g*(x-y)=1/(n:ℝ) := by
        dsimp only [g,y,gammaF]
        change (if 3*a ≤ x-e then _ else _)*(x-(if 3*a ≤ x-e then (1-2*(1-3*a)/((x-e-12*a+3)*n))*x else (1-4*a/(3*(x-e-a)*n))*x)) = _
        split
        next h =>
          have hne : x-e-12*a+3 ≠ 0 := by linarith
          change (1/(2*(1-3*a))*(1-(e+12*a-3)/x))*
            (x-(1-2*(1-3*a)/((x-e-12*a+3)*n))*x) = _
          rw [show 1-(e+12*a-3)/x = (x-e-12*a+3)/x by field_simp; ring]
          generalize hz : x-e-12*a+3 = z at hne ⊢
          field_simp
          ring
        next h =>
          dsimp [dl]
          field_simp
          ring
      have hg : 0<g := by
        dsimp only [g]
        split
        next h =>
          have hhi : (e+12*a-3)/x < 1 := (div_lt_one hx0).mpr (by linarith)
          exact mul_pos (by positivity) (sub_pos.mpr hhi)
        next =>
          exact mul_pos (by positivity) (sub_pos.mpr ((div_lt_one hx0).mpr (by linarith)))
      have hyx : y ≤ x := by
        by_contra! hh
        nlinarith [mul_neg_of_pos_of_neg hg (sub_neg.mpr hh),one_div_pos.mpr hn']
      have hyr : r ≤ y := by
        by_contra! hh
        have htan := pot_tan ha ha1 he hb hr0 hx
        change pot a e b x - pot a e b r ≤ g*(x-r) at htan
        have hlt := mul_lt_mul_of_pos_left (show x-r < x-y by linarith) hg
        have hj' : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
        have ht' := (div_le_div_of_nonneg_right hj' hn'.le).trans ht
        rw [add_div] at ht'
        change pot a e b β - pot a e b x ≤ _ at hL
        linarith
      have htan := pot_tan ha ha1 he hb (hr0.trans_le hyr) hyx
      change pot a e b x - pot a e b y ≤ g*(x-y) at htan
      change pot a e b β - pot a e b x ≤ _ at hL
      refine ⟨hyr,?_⟩
      change pot a e b β - pot a e b y ≤ ((j+1:ℕ):ℝ)/n
      rw [Nat.cast_add_one,add_div]
      linarith
  cases k with
  | zero => exact hrβ
  | succ k => exact (hi k le_rfl).1

private lemma budget {q a t : ℝ} (hq :
    2*(12*q-3)*log (3*q) = (1-3*q)*(3*log 3-4))
    (hq1 : q<1/3) (ha : 3/11 ≤ a) (hat : a<t) (htq : t<q) :
    1 < L a 0 (3*q) + H a 0 1 - H a 0 (3*q) - L a 0 t := by
  have ha0 : 0<a := by linarith
  have ht0 : 0<t := by linarith
  have hq0 : 0<q := by linarith
  have hpa : 0<1-3*a := by linarith
  have hpq : 0<1-3*q := by linarith
  have hc : L q 0 (3*q) + H q 0 1 - H q 0 (3*q) - L q 0 q = 1 := by
    unfold L H
    simp only [zero_add,log_one,mul_zero,sub_zero]
    rw [log_mul (by norm_num : (3:ℝ)≠0) hq0.ne'] at hq ⊢
    field_simp
    nlinarith [congrArg (fun r : ℝ => q*r) hq]
  have hlo : L q 0 (3*q)-L q 0 q ≤ L a 0 (3*q)-L a 0 q := by
    unfold L
    simp only [zero_add]
    field_simp
    nlinarith [mul_nonneg hq0.le (show 0≤q-a by linarith)]
  have hhi : H q 0 1-H q 0 (3*q) ≤ H a 0 1-H a 0 (3*q) := by
    have hl := log_le_sub_one_of_pos (show 0<3*q by positivity)
    unfold H
    simp only [zero_add,log_one,mul_zero,sub_zero]
    field_simp
    nlinarith [mul_nonneg (show 0≤q-a by linarith) (show 0 ≤ 3*q-1-log (3*q) by linarith)]
  have hstrict : L a 0 t < L a 0 q := by
    apply mul_lt_mul_of_pos_left _ (by positivity : 0<3/(4*a))
    have htan := tangent ha0.le ht0 hq0
    have hd' : 0 < 1-a/t := sub_pos.mpr ((div_lt_one ht0).mpr hat)
    simp only [zero_add]
    nlinarith [mul_neg_of_pos_of_neg hd' (sub_neg.mpr htq)]
  linarith


private lemma startVal {m : ℕ} {v : Finset (Fin m) → ℝ} {w : Finset (Fin m) → ℝ}
    {p : ℝ} (h : IsNormalAPSPartition Finset.univ v p w) : alg2Beta v w Finset.univ = 1 := by
  simp only [alg2Beta, Finset.inter_univ]
  rw [← h.1.1.2.2.1]
  apply Finset.sum_congr rfl
  intro S _
  rcases (h.1.1.1 S).eq_or_lt with hs|hs
  · simp [← hs]
  · simp [(h.2.2.1 S hs).1]

open Finset Set
private lemma crit : ∃ q : ℝ, 69/250<q ∧ q<1/3 ∧
    2*(12*q-3)*log (3*q) = (1-3*q)*(3*log 3-4) := by
  let f (x : ℝ) := 2*(12*x-3)*log (3*x) - (1-3*x)*(3*log 3-4)
  have hc : ContinuousOn f (Icc (69/250) (7/25)) := by
    intro x hx
    have hx' : 69/250 ≤ x := hx.1
    have hp : 3*x ≠ 0 := by linarith
    dsimp [f]
    fun_prop (disch := assumption)
  have hlo : 0 < f (69/250) := by
    have hh := abs_log_sub_add_sum_range_le (x:=43/250) (by norm_num) 5
    norm_num [sum_range_succ] at hh
    dsimp [f]
    norm_num
    linarith [(abs_le.mp hh).1, log_three_lt_d9]
  have hhi : f (7/25) ≤ 0 := by
    have hh := abs_log_sub_add_sum_range_le (x:=4/25) (by norm_num) 5
    norm_num [sum_range_succ] at hh
    dsimp [f]
    norm_num
    linarith [(abs_le.mp hh).2, log_three_gt_d9]
  obtain ⟨q,hq,hfq⟩ := intermediate_value_Icc' (by norm_num : (69/250:ℝ) ≤ 7/25) hc ⟨hhi,hlo.le⟩
  exact ⟨q,lt_of_le_of_ne hq.1 (fun h => by subst q; linarith),by linarith [hq.2],sub_eq_zero.mp hfq⟩

theorem solution (n : ℕ) (hn : 54 ≤ n) {m : ℕ} (v : Finset (Fin m) → ℝ)
    (hv : DSICHardRev.IsXOS v) (lam : Finset (Fin m) → ℝ)
    (hlam : IsNormalAPSPartition Finset.univ v (1 / (n : ℝ)) lam)
    (hsmall : SmallItems Finset.univ v (11 / 40 + 1 / 1000)) (k : ℕ) (hk : k + 1 ≤ n)
    (Ms : ℕ → Finset (Fin m)) (hrun : IsAlg2Run v lam (11 / 40 + 1 / 1000) k Ms) :
    11 / 40 + 1 / 1000 ≤ alg2Beta v lam (Ms k) := by
  let a : ℝ := 11/40+1/1000
  obtain ⟨q,hq,hq',heq⟩ := crit
  have ha : a < q := by norm_num [a] at *; linarith
  let t := (a+q)/2
  have hat : a<t := by dsimp [t]; linarith
  have htq : t<q := by dsimp [t]; linarith
  have ha0 : 0<a := by norm_num [a]
  have hb := budget heq hq' (by norm_num [a] : 3/11 ≤ a) hat htq
  have low (j : ℕ) (hj : j≤n) : t ≤ gammaF a n 1 0 j := by
    apply @fbar a 0 (3*q) t 1 n j (by norm_num [a]) (by norm_num [a]) le_rfl (by linarith)
      (by linarith) (by linarith) (by omega)
    have hj' : (j:ℝ)/(n:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast (show 0<n by omega))).mpr (by exact_mod_cast hj)
    exact hj'.trans (by simpa [pot,show ¬(1≤3*q) by linarith,show t≤3*q by linarith] using hb.le)
  have hi (j : ℕ) (hj : j≤k) : gammaF a n 1 0 (j+1) ≤ alg2Beta v lam (Ms j) := by
    induction j with
    | zero => simp [gammaF,hrun.1,startVal hlam]
    | succ j ih =>
      let x := gammaF a n 1 0 (j+1)
      have hx : a < x := hat.trans_le (low _ (by omega))
      have hh := ih (by omega)
      have hpart : IsAlg2Run v lam a (j+1) Ms := ⟨hrun.1,fun i hi => hrun.2 i (by omega)⟩
      have hs := (corollary_A_2 (by omega : 1≤n) a ha0 (by norm_num [a]) v hv lam hlam hsmall
        (j+1) (by omega) (by omega) Ms hpart x hx (by simpa using hh)).2
      let f := if 3*a≤x then 1-2*(1-3*a)/((x-12*a+3)*n) else 1-4*a/(3*(x-a)*n)
      have he : gammaF a n 1 0 (j+2) = f*x := by
        by_cases h : 3*a≤x <;> simp [gammaF,f,← show gammaF a n 1 0 (j+1) = x from rfl,h] at *
      have hy := low (j+2) (by omega)
      rw [he] at hy ⊢
      have hf : 0 ≤ f := by by_contra! h; nlinarith [mul_neg_of_neg_of_pos h (ha0.trans hx)]
      apply (mul_le_mul_of_nonneg_left hh hf).trans
      by_cases h : 3*a≤x
      · simpa [f,h] using hs.1 (by norm_num [a]) (by norm_num [a]) h
      · simpa [f,h] using hs.2 (by norm_num [a]) (lt_of_not_ge h)
  exact (hat.le.trans (low _ hk)).trans (hi k le_rfl)
