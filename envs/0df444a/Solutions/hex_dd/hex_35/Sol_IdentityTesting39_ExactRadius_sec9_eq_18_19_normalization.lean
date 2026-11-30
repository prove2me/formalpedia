-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.sec9_eq_18_19_normalization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:44:08.305128+00:00
-- url     : https://prove2.me/submissions/dffffb23-f861-4a94-96d2-a8db95347d4f

import Definitions.hex_58.hex_cf.Def_IdentityTesting39_ExactRadius_Sec9Prior

open MeasureTheory ProbabilityTheory IdentityTesting39.ExactRadius
open scoped BigOperators ENNReal

namespace Sec9N

/-- Shared-background inequality: (√(b+c a) − √(b+a))² ≤ a (√c − 1)². -/
lemma shared_bg (b a c : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (Real.sqrt (b + c*a) - Real.sqrt (b + a))^2 ≤ a * (Real.sqrt c - 1)^2 := by
  set s := Real.sqrt c with hs
  set t := Real.sqrt a with ht
  set x := Real.sqrt (b + c*a) with hx
  set y := Real.sqrt (b + a) with hy
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hss : s^2 = c := Real.sq_sqrt hc
  have htt : t^2 = a := Real.sq_sqrt ha
  have hxx : x^2 = b + c*a := Real.sq_sqrt (by positivity)
  have hyy : y^2 = b + a := Real.sq_sqrt (by positivity)
  rw [← htt]
  rcases eq_or_lt_of_le ht0 with h0 | hpos
  · rw [← h0] at htt
    have : a = 0 := by rw [← htt]; ring
    have hxy : x = y := by rw [hx, hy, this]; simp
    rw [hxy, ← h0]; simp
  have hxst : s*t ≤ x := by
    apply abs_le_of_sq_le_sq' _ hx0 |>.2
    · nlinarith
  have hyt : t ≤ y := by
    apply abs_le_of_sq_le_sq' _ hy0 |>.2
    · nlinarith
  have hsum : t*(s+1) ≤ x + y := by nlinarith
  have hprod : (x - y)^2 * (x + y)^2 = (t^2*(s-1))^2 * (s+1)^2 := by
    have : (x-y)*(x+y) = x^2 - y^2 := by ring
    rw [← mul_pow, this, hxx, hyy, ← hss, ← htt]; ring
  have hpos2 : 0 < (t*(s+1))^2 := by positivity
  have key : (x - y)^2 * (t*(s+1))^2 ≤ (t^2*(s-1)^2) * (t*(s+1))^2 := by
    calc (x - y)^2 * (t*(s+1))^2 ≤ (x - y)^2 * (x + y)^2 := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact pow_le_pow_left₀ (by positivity) hsum 2
      _ = (t^2*(s-1)^2) * (t*(s+1))^2 := by rw [hprod]; ring
  exact le_of_mul_le_mul_right key hpos2

end Sec9N

open Sec9N in
theorem solution {ι : Type} [Fintype ι] (q U : ι → ℝ) (ε : ℝ)
    (hq : ProbabilityVector q) (hε : 0 < ε) (hU : ∀ i, 0 ≤ U i) :
    ProbabilityVector (deficitNormalization q ε U) ∧
    (GoodNormalization q ε U →
      FoundationsRL.GeneralDM.totalVariationDiscrete (deficitNormalization q ε U) q =
        totalDeficit q U ∧
      (∑ i, (Real.sqrt (deficitNormalization q ε U i) - Real.sqrt (U i))^2) ≤
        2 * (∑ i, U i - 1)^2 / ε) := by
  classical
  have hq0 : ∀ i, 0 ≤ q i := hq.1
  have hq1 : ∑ i, q i = 1 := hq.2
  set D := totalDeficit q U with hD
  set E := totalExcess q U with hE
  have hmin : ∀ i, min (U i) (q i) = q i - max (q i - U i) 0 := by
    intro i; rcases le_total (U i) (q i) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have hDE : D - E = 1 - ∑ i, U i := by
    rw [hD, hE, totalDeficit, totalExcess, ← Finset.sum_sub_distrib, ← hq1,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (U i) (q i) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  by_cases hG : GoodNormalization q ε U
  · have hp : deficitNormalization q ε U =
        fun i => min (U i) (q i) + D / E * max (U i - q i) 0 := by
      unfold deficitNormalization; rw [if_pos hG]
    obtain ⟨hDg, hEg⟩ := hG
    have hDpos : 0 < D := by linarith
    have hEne : E ≠ 0 := hEg.ne'
    have hc : 0 ≤ D / E := div_nonneg hDpos.le hEg.le
    have hsum_p : ∑ i, (min (U i) (q i) + D / E * max (U i - q i) 0) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp_rw [hmin]
      rw [Finset.sum_sub_distrib, hq1]
      change 1 - D + D / E * E = 1
      rw [div_mul_cancel₀ D hEne]; ring
    refine ⟨?_, fun _ => ⟨?_, ?_⟩⟩
    · rw [hp]
      refine ⟨fun i => add_nonneg (le_min (hU i) (hq0 i))
        (mul_nonneg hc (le_max_right _ _)), hsum_p⟩
    · rw [hp, FoundationsRL.GeneralDM.totalVariationDiscrete]
      have : ∀ i, |min (U i) (q i) + D / E * max (U i - q i) 0 - q i| =
          max (q i - U i) 0 + D / E * max (U i - q i) 0 := by
        intro i
        rcases le_total (U i) (q i) with h | h
        · rw [min_eq_left h, max_eq_left (by linarith : 0 ≤ q i - U i),
            max_eq_right (by linarith : U i - q i ≤ 0), abs_of_nonpos (by linarith)]; ring
        · rw [min_eq_right h, max_eq_right (by linarith : q i - U i ≤ 0),
            max_eq_left (by linarith : 0 ≤ U i - q i)]
          rw [abs_of_nonneg (by simp only [add_sub_cancel_left]; exact mul_nonneg hc (by linarith))]
          ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      change 1/2 * (D + D / E * E) = D
      rw [div_mul_cancel₀ D hEne]; ring
    · rw [hp]
      have hpt : ∀ i, (Real.sqrt (min (U i) (q i) + D / E * max (U i - q i) 0) -
          Real.sqrt (U i))^2 ≤ max (U i - q i) 0 * (Real.sqrt (D/E) - 1)^2 := by
        intro i
        rcases le_total (U i) (q i) with h | h
        · rw [min_eq_left h, max_eq_right (by linarith : U i - q i ≤ 0)]; simp
        · rw [min_eq_right h, max_eq_left (by linarith : 0 ≤ U i - q i)]
          have := shared_bg (q i) (U i - q i) (D/E) (hq0 i) (by linarith) hc
          rwa [show q i + (U i - q i) = U i by ring] at this
      have hstep : ∑ i, (Real.sqrt (min (U i) (q i) + D / E * max (U i - q i) 0) -
          Real.sqrt (U i))^2 ≤ (Real.sqrt D - Real.sqrt E)^2 := by
        refine (Finset.sum_le_sum fun i _ => hpt i).trans (le_of_eq ?_)
        rw [← Finset.sum_mul]
        change E * (Real.sqrt (D/E) - 1)^2 = _
        have hEs : Real.sqrt E ^ 2 = E := Real.sq_sqrt hEg.le
        have hEsp : 0 < Real.sqrt E := Real.sqrt_pos.2 hEg
        rw [Real.sqrt_div' _ hEg.le]
        field_simp
        rw [hEs]
      have hfin : (Real.sqrt D - Real.sqrt E)^2 ≤ 2 * (∑ i, U i - 1)^2 / ε := by
        have hDs : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDpos.le
        have hEs : Real.sqrt E ^ 2 = E := Real.sq_sqrt hEg.le
        have h0 := Real.sqrt_nonneg D
        have h1 := Real.sqrt_nonneg E
        have hk : (Real.sqrt D - Real.sqrt E)^2 * D ≤ (D - E)^2 := by
          have e1 : (Real.sqrt D - Real.sqrt E)*(Real.sqrt D + Real.sqrt E) = D - E := by
            ring_nf; rw [hDs, hEs]
          have : (D - E)^2 = (Real.sqrt D - Real.sqrt E)^2 * (Real.sqrt D + Real.sqrt E)^2 := by
            rw [← e1]; ring
          rw [this]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          nlinarith
        rw [hDE] at hk
        rw [le_div_iff₀ hε]
        have h2 : (Real.sqrt D - Real.sqrt E)^2 * (ε/2) ≤ (Real.sqrt D - Real.sqrt E)^2 * D :=
          mul_le_mul_of_nonneg_left hDg (sq_nonneg _)
        nlinarith
      exact hstep.trans hfin
  · have hp : deficitNormalization q ε U = q := by
      unfold deficitNormalization; rw [if_neg hG]
    rw [hp]
    exact ⟨hq, fun h => absurd h hG⟩
