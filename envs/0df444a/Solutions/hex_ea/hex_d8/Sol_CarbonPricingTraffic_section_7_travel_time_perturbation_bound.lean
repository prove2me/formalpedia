-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_travel_time_perturbation_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:02:01.912125+00:00
-- url     : https://prove2.me/submissions/70bf47e5-70c5-485d-99c4-753d11cfb072

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_d9.hex_5a.Thm_CarbonPricingTraffic_lemma_4_1_weighted_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Lτ : ℝ) (hLτ0 : 0 ≤ Lτ)
    (hLτ : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      Real.sqrt (∑ ip, (τ x ip - τ y ip) ^ 2) ≤ Lτ * Real.sqrt (∑ ip, (x ip - y ip) ^ 2))
    (g0 : J → N.Path → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (ls : J → ℝ) (xstar : N.Flow) (hxstar : xstar ∈ N.WE τ (Inst.constExt g0) ls)
    (l : J → ℝ) (x : N.Flow) (hx : x ∈ N.WE τ (Inst.constExt g0) l) :
    |∑ ip, τ x ip * x ip - ∑ ip, τ xstar ip * xstar ip| ≤
      (Lτ * Real.sqrt (∑ ip, xstar ip ^ 2) + Real.sqrt (∑ ip, τ xstar ip ^ 2)) *
          (Real.sqrt (∑ j, w j * ∑ ip, g0 j ip ^ 2) / μ) *
          Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) +
        Lτ * (Real.sqrt (∑ j, w j * ∑ ip, g0 j ip ^ 2) / μ) ^ 2 *
          Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) ^ 2 := by
  set s := Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) with hs
  set K := Real.sqrt (∑ j, w j * ∑ ip, g0 j ip ^ 2) / μ with hK
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hK0 : 0 ≤ K := by positivity
  -- Cauchy–Schwarz with absolute values
  have hcs : ∀ a b : N.Flow, |∑ ip, a ip * b ip| ≤
      Real.sqrt (∑ ip, a ip ^ 2) * Real.sqrt (∑ ip, b ip ^ 2) := by
    intro a b
    rw [abs_le]
    constructor
    · have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun ip => -a ip) b
      have e1 : ∑ ip, (fun ip => -a ip) ip * b ip = -∑ ip, a ip * b ip := by
        simp [neg_mul, Finset.sum_neg_distrib]
      have e2 : ∑ ip, (fun ip => -a ip) ip ^ 2 = ∑ ip, a ip ^ 2 := by simp
      rw [e1, e2] at h
      linarith
    · exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
  have hxF : x ∈ N.feasible := hx.1
  have hxsF : xstar ∈ N.feasible := hxstar.1
  set d := Real.sqrt (∑ ip, (x ip - xstar ip) ^ 2) with hd
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hdK : d ≤ K * s := by
    have h := (lemma_4_1_weighted_lipschitz N τ μ hμ hsm g0 w hw ls l xstar x hxstar hx).1
    rw [hK, div_mul_eq_mul_div, le_div_iff₀ hμ]
    linarith
  set e := Real.sqrt (∑ ip, (τ x ip - τ xstar ip) ^ 2) with he
  have he : e ≤ Lτ * d := hLτ x hxF xstar hxsF
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  set X := Real.sqrt (∑ ip, xstar ip ^ 2) with hX
  set Tst := Real.sqrt (∑ ip, τ xstar ip ^ 2) with hT
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hT0 : 0 ≤ Tst := Real.sqrt_nonneg _
  have hsplit : ∑ ip, τ x ip * x ip - ∑ ip, τ xstar ip * xstar ip =
      ∑ ip, (τ x ip - τ xstar ip) * (x ip - xstar ip) +
        ∑ ip, (τ x ip - τ xstar ip) * xstar ip + ∑ ip, τ xstar ip * (x ip - xstar ip) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ip _ => ?_
    ring
  have h1 := hcs (fun ip => τ x ip - τ xstar ip) (fun ip => x ip - xstar ip)
  have h2 := hcs (fun ip => τ x ip - τ xstar ip) xstar
  have h3 := hcs (fun ip => τ xstar ip) (fun ip => x ip - xstar ip)
  have hbound : |∑ ip, τ x ip * x ip - ∑ ip, τ xstar ip * xstar ip| ≤ e * d + e * X + Tst * d := by
    rw [hsplit]
    calc _ ≤ |∑ ip, (τ x ip - τ xstar ip) * (x ip - xstar ip) +
          ∑ ip, (τ x ip - τ xstar ip) * xstar ip| + |∑ ip, τ xstar ip * (x ip - xstar ip)| :=
          abs_add_le _ _
      _ ≤ |∑ ip, (τ x ip - τ xstar ip) * (x ip - xstar ip)| +
          |∑ ip, (τ x ip - τ xstar ip) * xstar ip| + |∑ ip, τ xstar ip * (x ip - xstar ip)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ e * d + e * X + Tst * d := by
          linarith
  have hed : e * d ≤ Lτ * d * d := mul_le_mul_of_nonneg_right he hd0
  have heX : e * X ≤ Lτ * d * X := mul_le_mul_of_nonneg_right he hX0
  have hdd : d * d ≤ (K * s) * (K * s) := mul_le_mul hdK hdK hd0 (mul_nonneg hK0 hs0)
  have hc : 0 ≤ Lτ * X + Tst := by positivity
  have hlin : (Lτ * X + Tst) * d ≤ (Lτ * X + Tst) * (K * s) := mul_le_mul_of_nonneg_left hdK hc
  have hq : Lτ * (d * d) ≤ Lτ * ((K * s) * (K * s)) := mul_le_mul_of_nonneg_left hdd hLτ0
  calc _ ≤ e * d + e * X + Tst * d := hbound
    _ ≤ Lτ * (d * d) + (Lτ * X + Tst) * d := by nlinarith
    _ ≤ Lτ * ((K * s) * (K * s)) + (Lτ * X + Tst) * (K * s) := by linarith
    _ = _ := by ring
