-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_lc_two_core
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T15:08:12.963229+00:00
-- url     : https://prove2.me/submissions/a5758861-1d52-4759-8b99-97b13574fc28
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_60.hex_38.Thm_OfflineStochMatch_Attenuation_side_lc_two_core_pf

namespace OfflineStochMatch.Attenuation.CoreProof

open intervalIntegral

/-- `1 - ∏ (1 - a_g) = Σ_f a_f ∫₀¹ ∏_{g ≠ f} (1 - v a_g) dv`. -/
lemma prod_ftc {ι : Type} [DecidableEq ι] (D : Finset ι) (a : ι → ℝ) :
    1 - ∏ g ∈ D, (1 - a g) = ∑ f ∈ D, a f * ∫ v in (0:ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g) := by
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun v : ℝ => -∏ g ∈ D, (1 - v * a g))
      (∑ f ∈ D, a f * ∏ g ∈ D.erase f, (1 - x * a g)) x := by
    intro x _
    have h := HasDerivAt.fun_finsetProd (u := D) (f := fun g v => 1 - v * a g) (f' := fun g => -a g)
      (x := x) (fun g _ => by simpa using ((hasDerivAt_id' x).mul_const (a g)).const_sub 1)
    refine h.neg.congr_deriv ?_
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro f _; simp only [smul_eq_mul]; ring
  have hi : IntervalIntegrable (fun x : ℝ => ∑ f ∈ D, a f * ∏ g ∈ D.erase f, (1 - x * a g))
      MeasureTheory.volume 0 1 := by apply Continuous.intervalIntegrable; fun_prop
  have := integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_finsetSum] at this
  · simp only [intervalIntegral.integral_const_mul] at this
    rw [this]; simp; ring
  · intro f _; apply Continuous.intervalIntegrable; fun_prop

/-- `e^{-x}(1 - x²/2 - x³/2) ≤ 1 - x` on `[0,1]`. -/
lemma exp_mul_poly_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp (-x) * (1 - x ^ 2 / 2 - x ^ 3 / 2) ≤ 1 - x := by
  have ht : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
    have := Real.sum_le_exp_of_nonneg h0 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    norm_num at this
    linarith
  have hk : (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) * (1 - x) ≥ 1 - x ^ 2 / 2 - x ^ 3 / 2 := by
    nlinarith [pow_nonneg h0 3, pow_nonneg h0 4, mul_nonneg (pow_nonneg h0 3) (sub_nonneg.2 h1),
      mul_nonneg (pow_nonneg h0 4) (sub_nonneg.2 h1)]
  have hx : Real.exp x * (1 - x) ≥ 1 - x ^ 2 / 2 - x ^ 3 / 2 :=
    le_trans hk (mul_le_mul_of_nonneg_right ht (by linarith))
  have he : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-x)
  calc Real.exp (-x) * (1 - x ^ 2 / 2 - x ^ 3 / 2) ≤ Real.exp (-x) * (Real.exp x * (1 - x)) :=
        mul_le_mul_of_nonneg_left hx hp.le
    _ = 1 - x := by rw [← mul_assoc, he, one_mul]

/-- Weierstrass product inequality. -/
lemma one_sub_sum_le_prod {ι : Type} [DecidableEq ι] (E : Finset ι) (w : ι → ℝ)
    (hw : ∀ g ∈ E, 0 ≤ w g ∧ w g ≤ 1) : 1 - ∑ g ∈ E, w g ≤ ∏ g ∈ E, (1 - w g) := by
  induction E using Finset.induction_on with
  | empty => simp
  | insert y s hy ih =>
    rw [Finset.sum_insert hy, Finset.prod_insert hy]
    have ih' := ih (fun g hg => hw g (Finset.mem_insert_of_mem hg))
    have h1 := hw y (Finset.mem_insert_self y s)
    have hP0 : 0 ≤ ∏ g ∈ s, (1 - w g) :=
      Finset.prod_nonneg fun g hg => by linarith [(hw g (Finset.mem_insert_of_mem hg)).2]
    have hP1 : ∏ g ∈ s, (1 - w g) ≤ 1 :=
      Finset.prod_le_one (fun g hg => by linarith [(hw g (Finset.mem_insert_of_mem hg)).2])
        (fun g hg => by linarith [(hw g (Finset.mem_insert_of_mem hg)).1])
    nlinarith [mul_nonneg h1.1 (sub_nonneg.2 hP1)]

/-- Second-order product lower bound. -/
lemma prod_ge_exp_poly {ι : Type} [DecidableEq ι] (E : Finset ι) (a : ι → ℝ)
    (ha : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ 1) (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Real.exp (-(v * ∑ g ∈ E, a g)) *
        (1 - ∑ g ∈ E, ((v * a g) ^ 2 / 2 + (v * a g) ^ 3 / 2))
      ≤ ∏ g ∈ E, (1 - v * a g) := by
  have hx : ∀ g ∈ E, 0 ≤ v * a g ∧ v * a g ≤ 1 := fun g hg =>
    ⟨mul_nonneg hv0 (ha g hg).1, by nlinarith [(ha g hg).1, (ha g hg).2]⟩
  have hw : ∀ g ∈ E, 0 ≤ (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / 2 ∧
      (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / 2 ≤ 1 := by
    intro g hg
    obtain ⟨h0, h1⟩ := hx g hg
    constructor
    · positivity
    · nlinarith [pow_le_one₀ h0 h1 (n := 2), pow_le_one₀ h0 h1 (n := 3)]
  have hW := one_sub_sum_le_prod E _ hw
  have he : Real.exp (-(v * ∑ g ∈ E, a g)) = ∏ g ∈ E, Real.exp (-(v * a g)) := by
    rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]
  have hprod : (∏ g ∈ E, Real.exp (-(v * a g))) * ∏ g ∈ E, (1 - ((v * a g) ^ 2 / 2 + (v * a g) ^ 3 / 2))
      ≤ ∏ g ∈ E, (1 - v * a g) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro g hg; exact mul_nonneg (Real.exp_pos _).le (by linarith [(hw g hg).2])
    · intro g hg
      have := exp_mul_poly_le (v * a g) (hx g hg).1 (hx g hg).2
      linarith
  rw [he]
  calc _ ≤ (∏ g ∈ E, Real.exp (-(v * a g))) * ∏ g ∈ E, (1 - ((v * a g) ^ 2 / 2 + (v * a g) ^ 3 / 2)) :=
        mul_le_mul_of_nonneg_left hW (Finset.prod_nonneg fun g _ => (Real.exp_pos _).le)
    _ ≤ _ := hprod

end OfflineStochMatch.Attenuation.CoreProof

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.CoreProof in
theorem solution {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1)
    (hRlow : R ≤ 3 / 2) :
    0 ≤ 1 - ∏ g ∈ D, (1 - a g)
      - (∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g))
      - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by
  have key := side_lc_two_core_pf D a p hp ha R c K Θ hR hc hK hΘ hbud hRlow
  have ha1 : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ 1 := fun g hg =>
    ⟨(ha g hg).1, (ha g hg).2.trans (Real.exp_le_one_iff.2 (by linarith [(hp g hg).1]))⟩
  have hT : (∑ f ∈ D, (1 - p f) * a f * ∫ v in (0 : ℝ)..1,
            Real.exp (-(v * ∑ g ∈ D.erase f, a g)) *
              (1 - ∑ g ∈ D.erase f, ((v * a g) ^ 2 / 2 + (v * a g) ^ 3 / 2)))
      ≤ 1 - ∏ g ∈ D, (1 - a g)
        - (∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g)) := by
    rw [prod_ftc D a, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro f hf
    have hra : 0 ≤ (1 - p f) * a f := mul_nonneg (by linarith [(hp f hf).2]) (ha f hf).1
    have hle : (∫ v in (0 : ℝ)..1, Real.exp (-(v * ∑ g ∈ D.erase f, a g)) *
              (1 - ∑ g ∈ D.erase f, ((v * a g) ^ 2 / 2 + (v * a g) ^ 3 / 2)))
        ≤ ∫ v in (0 : ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g) := by
      apply intervalIntegral.integral_mono_on zero_le_one
      · apply Continuous.intervalIntegrable; fun_prop
      · apply Continuous.intervalIntegrable; fun_prop
      intro v hv
      exact prod_ge_exp_poly (D.erase f) a
        (fun g hg => ha1 g (Finset.mem_of_mem_erase hg)) v hv.1 hv.2
    have := mul_le_mul_of_nonneg_left hle hra
    have e : a f * (∫ v in (0 : ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g))
        - p f * a f * (∫ v in (0 : ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g))
        = (1 - p f) * a f * (∫ v in (0 : ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g)) := by ring
    rw [e]; exact this
  linarith
