-- Prove2me | solution 1 for PriceQualityService.optimal_uniform_iff_yValue
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T04:28:00.81595+00:00
-- url     : https://prove2.me/submissions/38ddb138-3bea-4df3-b7b7-2ab3e112f06f

import Mathlib
import Definitions.hex_d2.hex_d1.Def_PriceQualityService_IsOptimalUniform
import Definitions.hex_dd.hex_83.Def_PriceQualityService_yValue

open PriceQualityService

lemma pqs_util_eq {N : ℕ} (α s a b c p q t : Fin N → ℝ) (i : Fin N) :
    utility α s p q t i = netValue α s a b c q t i - margin a b c p q t i := by
  simp only [utility, netValue, margin]; ring

lemma pqs_y_nonneg {N : ℕ} (α s a b c q t : Fin N → ℝ) : 0 ≤ yValue α s a b c q t :=
  Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)

lemma pqs_profit_le {N : ℕ} (α s a b c p q t : Fin N → ℝ) (r : ℝ)
    (hr : r * Real.exp (r + 1) = yValue α s a b c q t) :
    profit α s a b c p q t ≤ r := by
  set x : Fin N → ℝ := fun i => Real.exp (utility α s p q t i) with hx
  have hxpos : ∀ i, 0 < x i := fun i => Real.exp_pos _
  have hD : 0 < 1 + ∑ j, x j := by
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => (hxpos j).le); linarith
  have key : ∀ i, (margin a b c p q t i - r) * x i ≤
      Real.exp (netValue α s a b c q t i) * Real.exp (-(r + 1)) := by
    intro i
    have h1 := Real.add_one_le_exp (margin a b c p q t i - r - 1)
    simp only [hx]; rw [pqs_util_eq α s a b c p q t i]
    have hsplit : Real.exp (netValue α s a b c q t i - margin a b c p q t i) =
        Real.exp (netValue α s a b c q t i) * Real.exp (-(r + 1)) *
          Real.exp (-(margin a b c p q t i - r - 1)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [hsplit]
    have hpos : 0 < Real.exp (netValue α s a b c q t i) * Real.exp (-(r + 1)) := by positivity
    have he : (margin a b c p q t i - r) * Real.exp (-(margin a b c p q t i - r - 1)) ≤ 1 := by
      have hep := Real.exp_pos (margin a b c p q t i - r - 1)
      rw [Real.exp_neg, mul_inv_le_iff₀ hep]; linarith
    calc (margin a b c p q t i - r) * (Real.exp (netValue α s a b c q t i) * Real.exp (-(r + 1)) *
          Real.exp (-(margin a b c p q t i - r - 1)))
        = (Real.exp (netValue α s a b c q t i) * Real.exp (-(r + 1))) *
            ((margin a b c p q t i - r) * Real.exp (-(margin a b c p q t i - r - 1))) := by ring
      _ ≤ (Real.exp (netValue α s a b c q t i) * Real.exp (-(r + 1))) * 1 :=
          mul_le_mul_of_nonneg_left he hpos.le
      _ = _ := by ring
  have hsum : ∑ i, (margin a b c p q t i - r) * x i ≤ r := by
    calc _ ≤ ∑ i, Real.exp (netValue α s a b c q t i) * Real.exp (-(r + 1)) :=
          Finset.sum_le_sum (fun i _ => key i)
      _ = yValue α s a b c q t * Real.exp (-(r + 1)) := by rw [yValue, Finset.sum_mul]
      _ = r := by rw [← hr, mul_assoc, ← Real.exp_add]; simp
  have hp : profit α s a b c p q t = (∑ i, margin a b c p q t i * x i) / (1 + ∑ j, x j) := by
    simp only [profit, choiceProb, hx, Finset.sum_div, mul_div_assoc]
  rw [hp, div_le_iff₀ hD]
  have hexp : ∑ i, (margin a b c p q t i - r) * x i =
      ∑ i, margin a b c p q t i * x i - r * ∑ i, x i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; ext i; ring
  rw [hexp] at hsum
  linarith

lemma pqs_profit_attain {N : ℕ} (α s a b c q t : Fin N → ℝ) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : r * Real.exp (r + 1) = yValue α s a b c q t) :
    profit α s a b c (fun i => r + 1 + c i * q i ^ 2 + t i * (a i - b i * q i)) q t = r := by
  set p : Fin N → ℝ := fun i => r + 1 + c i * q i ^ 2 + t i * (a i - b i * q i) with hpdef
  have hm : ∀ i, margin a b c p q t i = r + 1 := by intro i; simp only [margin, hpdef]; ring
  have hu : ∀ i, Real.exp (utility α s p q t i) =
      Real.exp (netValue α s a b c q t i) * Real.exp (-(r + 1)) := by
    intro i; rw [pqs_util_eq α s a b c p q t i, hm, ← Real.exp_add]; ring_nf
  have hy : yValue α s a b c q t = ∑ i, Real.exp (netValue α s a b c q t i) := rfl
  have hS : ∑ j, Real.exp (utility α s p q t j) = r := by
    simp_rw [hu]; rw [← Finset.sum_mul, ← hy, ← hr, mul_assoc, ← Real.exp_add]; simp
  simp only [profit, choiceProb, hm]
  rw [← Finset.mul_sum, ← Finset.sum_div, hS]
  have h1 : (1 : ℝ) + r ≠ 0 := by linarith
  field_simp
  ring

lemma pqs_root_exists (y : ℝ) (hy : 0 ≤ y) : ∃ r, 0 ≤ r ∧ r * Real.exp (r + 1) = y := by
  have hc : ContinuousOn (fun r : ℝ => r * Real.exp (r + 1)) (Set.Icc 0 y) := by fun_prop
  have h := intermediate_value_Icc hy hc
  have hmem : y ∈ Set.Icc ((fun r : ℝ => r * Real.exp (r + 1)) 0)
      ((fun r : ℝ => r * Real.exp (r + 1)) y) := by
    have : 1 ≤ Real.exp (y + 1) := Real.one_le_exp (by linarith)
    constructor
    · simp only [zero_mul]; exact hy
    · show y ≤ y * Real.exp (y + 1); nlinarith
  obtain ⟨r, hr, hfr⟩ := h hmem
  exact ⟨r, hr.1, hfr⟩

lemma pqs_f_mono {r r' : ℝ} (hr0 : 0 ≤ r') (h : r' ≤ r) :
    r' * Real.exp (r' + 1) ≤ r * Real.exp (r + 1) :=
  mul_le_mul h (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by linarith)

lemma pqs_f_strict {r r' : ℝ} (hr0 : 0 ≤ r) (h : r < r') :
    r * Real.exp (r + 1) < r' * Real.exp (r' + 1) := by
  have he : Real.exp (r + 1) < Real.exp (r' + 1) := Real.exp_lt_exp.mpr (by linarith)
  calc r * Real.exp (r + 1) ≤ r * Real.exp (r' + 1) := mul_le_mul_of_nonneg_left he.le hr0
    _ < r' * Real.exp (r' + 1) := mul_lt_mul_of_pos_right h (Real.exp_pos _)

theorem solution {N : ℕ} (α s a b c : Fin N → ℝ) (Q : Set (Fin N → ℝ))
    (ts tl : ℝ) (q : Fin N → ℝ) (t : ℝ) :
    (∃ p : Fin N → ℝ, IsOptimalUniform α s a b c Q ts tl p q t) ↔
      (q ∈ Q ∧ t ∈ Set.Icc ts tl ∧
        ∀ q' ∈ Q, ∀ t' ∈ Set.Icc ts tl,
          yValue α s a b c q' (fun _ => t') ≤ yValue α s a b c q (fun _ => t)) := by
  constructor
  · rintro ⟨p, hq, ht, hopt⟩
    refine ⟨hq, ht, fun q' hq' t' ht' => ?_⟩
    obtain ⟨r, hr0, hr⟩ := pqs_root_exists _ (pqs_y_nonneg α s a b c q (fun _ => t))
    obtain ⟨r', hr0', hr'⟩ := pqs_root_exists _ (pqs_y_nonneg α s a b c q' (fun _ => t'))
    have h1 := pqs_profit_attain α s a b c q' (fun _ => t') r' hr0' hr'
    have h2 := hopt (fun i => r' + 1 + c i * q' i ^ 2 + t' * (a i - b i * q' i)) q' t' hq' ht'
    have h3 := pqs_profit_le α s a b c p q (fun _ => t) r hr
    have hrr : r' ≤ r := by linarith
    rw [← hr, ← hr']; exact pqs_f_mono hr0' hrr
  · rintro ⟨hq, ht, hmax⟩
    obtain ⟨r, hr0, hr⟩ := pqs_root_exists _ (pqs_y_nonneg α s a b c q (fun _ => t))
    have hA := pqs_profit_attain α s a b c q (fun _ => t) r hr0 hr
    refine ⟨fun i => r + 1 + c i * q i ^ 2 + t * (a i - b i * q i), hq, ht,
      fun p' q' t' hq' ht' => ?_⟩
    obtain ⟨r', hr0', hr'⟩ := pqs_root_exists _ (pqs_y_nonneg α s a b c q' (fun _ => t'))
    have h3 := pqs_profit_le α s a b c p' q' (fun _ => t') r' hr'
    have hle : r' ≤ r := by
      by_contra hlt; push Not at hlt
      have h4 := pqs_f_strict hr0 hlt
      have h5 := hmax q' hq' t' ht'
      linarith
    calc profit α s a b c p' q' (fun _ => t') ≤ r' := h3
      _ ≤ r := hle
      _ = _ := hA.symm

