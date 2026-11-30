-- Prove2me | solution 1 for NondualStable.Optimization.head_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:31:36.366937+00:00
-- url     : https://prove2.me/submissions/8feef630-ad86-4e87-8b43-4f5992405cf5

import Definitions.hex_38.hex_e2.Def_NondualStable_Optimization_Geometry

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace HeadTailAux

lemma lp_eq {d : ℕ} (p : ℝ≥0∞) (hp : 1 ≤ p) (hpt : p ≠ ⊤) (x : Vec d) :
    NondualStable.Optimization.lpNorm p x = (∑ i, |x i| ^ p.toReal) ^ (1 / p.toReal) := by
  have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  unfold NondualStable.Optimization.lpNorm RegimeDRCVaR.normM
  rw [PiLp.norm_eq_sum (by linarith)]
  rfl

lemma lp_top {d : ℕ} (x : Vec d) :
    NondualStable.Optimization.lpNorm ⊤ x = ⨆ i, |x i| := by
  unfold NondualStable.Optimization.lpNorm RegimeDRCVaR.normM
  rw [PiLp.norm_eq_ciSup]
  rfl

lemma abs_le_lp {d : ℕ} (r : ℝ≥0∞) (hr : 1 ≤ r) (x : Vec d) (i : Fin d) :
    |x i| ≤ NondualStable.Optimization.lpNorm r x := by
  have : Fact (1 ≤ r) := ⟨hr⟩
  unfold NondualStable.Optimization.lpNorm RegimeDRCVaR.normM
  simpa using PiLp.norm_apply_le (WithLp.toLp r x) i

lemma lp_zero {d : ℕ} (r : ℝ≥0∞) (hr : 1 ≤ r) :
    NondualStable.Optimization.lpNorm r (0 : Vec d) = 0 := by
  have : Fact (1 ≤ r) := ⟨hr⟩
  unfold NondualStable.Optimization.lpNorm RegimeDRCVaR.normM
  simp

lemma recip_ne_top (p : ℝ≥0∞) : recip p = (p.toReal)⁻¹ := by
  unfold recip; rw [ENNReal.toReal_inv]

lemma recip_top : recip ⊤ = 0 := by simp [recip]

lemma recip_one : recip 1 = 1 := by simp [recip]

lemma core_head {d H : ℕ} (hH : 1 ≤ H) {a R : ℝ} (ha : 1 ≤ a) (hR : 0 < R) (x : Vec d)
    (hS : ∑ i, |x i| ^ a ≤ R ^ a) :
    ∑ i, |(if R * (H : ℝ) ^ (-a⁻¹) < |x i| then x i else 0)| ≤ R * (H : ℝ) ^ (1 - a⁻¹) := by
  have ha0 : 0 < a := by linarith
  have ha0' : a ≠ 0 := ha0.ne'
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  set thr := R * (H : ℝ) ^ (-a⁻¹) with hthr
  have hthr0 : 0 < thr := by positivity
  have hthra : thr ^ a = R ^ a * (H : ℝ)⁻¹ := by
    rw [hthr, Real.mul_rpow hR.le (by positivity), ← Real.rpow_mul hH0.le, neg_mul,
      inv_mul_cancel₀ ha0', Real.rpow_neg_one]
  set A := Finset.univ.filter (fun i => thr < |x i|) with hA
  have hsumA : ∑ i ∈ A, |x i| ^ a ≤ R ^ a :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Real.rpow_nonneg (abs_nonneg _) _)) hS
  have hRa : 0 < R ^ a := by positivity
  have hcard : (A.card : ℝ) ≤ H := by
    have h1 : A.card • (R ^ a * (H : ℝ)⁻¹) ≤ ∑ i ∈ A, |x i| ^ a := by
      refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ?_
      rw [← hthra]
      exact Real.rpow_le_rpow hthr0.le (Finset.mem_filter.1 hi).2.le ha0.le
    rw [nsmul_eq_mul] at h1
    have h2 : (A.card : ℝ) * (R ^ a * (H : ℝ)⁻¹) ≤ R ^ a := h1.trans hsumA
    have h3 : (A.card : ℝ) * (H : ℝ)⁻¹ ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ hRa
      calc R ^ a * ((A.card : ℝ) * (H : ℝ)⁻¹) = (A.card : ℝ) * (R ^ a * (H : ℝ)⁻¹) := by ring
        _ ≤ R ^ a := h2
        _ = R ^ a * 1 := (mul_one _).symm
    rwa [← div_eq_mul_inv, div_le_one hH0] at h3
  have hu : ∑ i, |(if thr < |x i| then x i else 0)| = ∑ i ∈ A, |x i| := by
    rw [hA, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hsum0 : 0 ≤ ∑ i ∈ A, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have key := Real.rpow_sum_le_const_mul_sum_rpow A x ha
  have k2 : (∑ i ∈ A, |x i|) ^ a ≤ (H : ℝ) ^ (a - 1) * R ^ a := by
    calc _ ≤ _ := key
      _ ≤ (H : ℝ) ^ (a - 1) * R ^ a :=
        mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by linarith)) hsumA
          (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
  rw [hu, ← Real.rpow_le_rpow_iff hsum0 (by positivity) ha0, Real.mul_rpow hR.le (by positivity),
    ← Real.rpow_mul hH0.le, show (1 - a⁻¹) * a = a - 1 by field_simp, mul_comm]
  exact k2

lemma core_tail {d H : ℕ} (hH : 1 ≤ H) {a b R : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hR : 0 < R)
    (x : Vec d) (hS : ∑ i, |x i| ^ a ≤ R ^ a) :
    (∑ i, |x i - (if R * (H : ℝ) ^ (-a⁻¹) < |x i| then x i else 0)| ^ b) ^ (1 / b) ≤
      R * (H : ℝ) ^ (b⁻¹ - a⁻¹) := by
  have ha0 : 0 < a := by linarith
  have ha0' : a ≠ 0 := ha0.ne'
  have hb0 : 0 < b := by linarith
  have hb0' : b ≠ 0 := hb0.ne'
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  set thr := R * (H : ℝ) ^ (-a⁻¹) with hthr
  have hthr0 : 0 < thr := by positivity
  have hterm : ∀ i, |x i - (if thr < |x i| then x i else 0)| ^ b ≤ thr ^ (b - a) * |x i| ^ a := by
    intro i
    split_ifs with h
    · rw [sub_self, abs_zero, Real.zero_rpow hb0']; positivity
    · replace h := not_lt.1 h
      rw [sub_zero]
      have e1 : |x i| ^ b = |x i| ^ (b - a) * |x i| ^ a := by
        rw [← Real.rpow_add' (abs_nonneg _) (by ring_nf; exact hb0')]; congr 1; ring
      rw [e1]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) h (by linarith))
        (Real.rpow_nonneg (abs_nonneg _) _)
  have hP : ∑ i, |x i - (if thr < |x i| then x i else 0)| ^ b ≤ thr ^ (b - a) * R ^ a := by
    calc _ ≤ ∑ i, thr ^ (b - a) * |x i| ^ a := Finset.sum_le_sum fun i _ => hterm i
      _ = thr ^ (b - a) * ∑ i, |x i| ^ a := by rw [← Finset.mul_sum]
      _ ≤ thr ^ (b - a) * R ^ a := mul_le_mul_of_nonneg_left hS (by positivity)
  have heq : thr ^ (b - a) * R ^ a = (R * (H : ℝ) ^ (b⁻¹ - a⁻¹)) ^ b := by
    rw [hthr, Real.mul_rpow hR.le (by positivity), Real.mul_rpow hR.le (by positivity),
      ← Real.rpow_mul hH0.le, ← Real.rpow_mul hH0.le,
      show -a⁻¹ * (b - a) = (b⁻¹ - a⁻¹) * b by field_simp; ring,
      mul_right_comm, ← Real.rpow_add hR, sub_add_cancel]
  have hP0 : 0 ≤ ∑ i, |x i - (if thr < |x i| then x i else 0)| ^ b :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hP0 _) (by positivity) hb0,
    ← Real.rpow_mul hP0, one_div_mul_cancel hb0', Real.rpow_one, ← heq]
  exact hP

lemma main {d H : ℕ} (hH : 1 ≤ H) (p s : ℝ≥0∞) (hp : 1 ≤ p) (hps : p ≤ s) (R : ℝ) (hR : 0 ≤ R)
    (x : Vec d) (hx : NondualStable.Optimization.lpNorm p x ≤ R) :
    NondualStable.Optimization.lpNorm 1 (head p R H x) ≤ radius p 1 R H ∧
      NondualStable.Optimization.lpNorm s (x - head p R H x) ≤ radius p s R H := by
  have hs : 1 ≤ s := hp.trans hps
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  rcases hR.eq_or_lt with rfl | hR0
  · have hx0 : x = 0 := funext fun i =>
      abs_eq_zero.1 (le_antisymm ((abs_le_lp p hp x i).trans hx) (abs_nonneg _))
    subst hx0
    have h0 : head p 0 H (0 : Vec d) = 0 := funext fun i => by simp [head]
    rw [h0, sub_zero, lp_zero 1 le_rfl, lp_zero s hs]
    simp [radius]
  rcases eq_or_ne p ⊤ with rfl | hpt
  · have hs' : s = ⊤ := top_le_iff.1 hps
    subst hs'
    have h0 : head ⊤ R H x = 0 := funext fun i => by
      simp only [head, recip_top, neg_zero, Real.rpow_zero, mul_one]
      rw [if_neg (not_lt.2 ((abs_le_lp ⊤ le_top x i).trans hx))]
      rfl
    rw [h0, sub_zero, lp_zero 1 le_rfl]
    simp only [radius, recip_top, recip_one, sub_zero, sub_self, Real.rpow_zero, mul_one]
    exact ⟨by positivity, hx⟩
  · have ha1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
    have ha0 : 0 < p.toReal := by linarith
    have hS : ∑ i, |x i| ^ p.toReal ≤ R ^ p.toReal := by
      rw [lp_eq p hp hpt] at hx
      have hsn : 0 ≤ ∑ i, |x i| ^ p.toReal :=
        Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
      have := Real.rpow_le_rpow (Real.rpow_nonneg hsn _) hx ha0.le
      rwa [← Real.rpow_mul hsn, one_div_mul_cancel ha0.ne', Real.rpow_one] at this
    have hrp : recip p = (p.toReal)⁻¹ := recip_ne_top p
    constructor
    · rw [lp_eq 1 le_rfl ENNReal.one_ne_top]
      simp only [ENNReal.toReal_one, Real.rpow_one, div_one, radius, recip_one, hrp, head]
      exact core_head hH ha1 hR0 x hS
    · rcases eq_or_ne s ⊤ with rfl | hst
      · rw [lp_top]
        simp only [radius, hrp, recip_top, zero_sub]
        refine Real.iSup_le (fun i => ?_) (by positivity)
        simp only [head, hrp, Pi.sub_apply]
        split_ifs with h
        · rw [sub_self, abs_zero]; positivity
        · rw [sub_zero]; exact not_lt.1 h
      · have hab : p.toReal ≤ s.toReal := ENNReal.toReal_mono hst hps
        rw [lp_eq s hs hst]
        simp only [radius, hrp, recip_ne_top s, head, Pi.sub_apply]
        exact core_tail hH ha1 hab hR0 x hS

end HeadTailAux

theorem solution (d H : ℕ) (hd : 0 < d) (hH : 1 ≤ H)
    (p s : ℝ≥0∞) (hp : 1 ≤ p) (hps : p ≤ s) (R : ℝ) (hR : 0 ≤ R)
    (x : Vec d) (hx : x ∈ ball p R) :
    lpNorm 1 (head p R H x) ≤ radius p 1 R H ∧
    lpNorm s (x - head p R H x) ≤ radius p s R H ∧
    ∀ y ∈ ball (d := d) p R, ∃ u ∈ ball 1 (radius p 1 R H),
      ∃ v ∈ ball s (radius p s R H), y = u + v := by
  have key := fun (y : Vec d) (hy : y ∈ ball (d := d) p R) => HeadTailAux.main hH p s hp hps R hR y hy
  exact ⟨(key x hx).1, (key x hx).2, fun y hy =>
    ⟨head p R H y, (key y hy).1, y - head p R H y, (key y hy).2, (add_sub_cancel _ _).symm⟩⟩
