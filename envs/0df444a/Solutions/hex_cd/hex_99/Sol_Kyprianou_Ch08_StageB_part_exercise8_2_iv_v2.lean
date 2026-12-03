-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_2_iv_v2
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T08:04:40.711152+00:00
-- url     : https://prove2.me/submissions/3b88fe72-4d4f-492e-9edc-bf97650826ec

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution : Kyprianou.Ch08.StageB.exercise8_2_iv := by
  intro q x W hq hx hW
  classical
  -- The right root of β²/2 = q is √(2q); the root set is a singleton.
  have hPhi : Phi (fun β : ℝ => β ^ 2 / 2) q = Real.sqrt (2 * q) := by
    have hset : RightRootSet (fun β : ℝ => β ^ 2 / 2) q = {Real.sqrt (2 * q)} := by
      ext β
      simp only [RightRootSet, mem_setOf_eq, mem_singleton_iff]
      constructor
      · rintro ⟨hβ, hβ2⟩
        have hsq : β ^ 2 = 2 * q := by
          have h2 : β ^ 2 / 2 = q := hβ2
          linarith
        rw [← Real.sqrt_sq hβ, hsq]
      · intro hβ
        rw [hβ]
        refine ⟨Real.sqrt_nonneg _, ?_⟩
        show (Real.sqrt (2 * q)) ^ 2 / 2 = q
        rw [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * q)]
        ring
    rw [Phi, hset]
    exact csSup_singleton _
  -- The explicit Brownian scale candidate.
  set V : ℝ → ℝ := fun y => if y < 0 then (0 : ℝ)
    else if q = 0 then 2 * y
    else Real.sqrt (2 / q) * Real.sinh (Real.sqrt (2 * q) * y) with hVdef
  have hV_of_nonneg : ∀ y : ℝ, 0 ≤ y → V y =
      if q = 0 then 2 * y
      else Real.sqrt (2 / q) * Real.sinh (Real.sqrt (2 * q) * y) := by
    intro y hy
    rw [hVdef]
    simp only [if_neg (not_lt.mpr hy)]
  have hVneg : ∀ y : ℝ, y < 0 → V y = 0 := by
    intro y hy
    rw [hVdef]
    simp only [if_pos hy]
  have hVnonneg : ∀ y : ℝ, 0 ≤ V y := by
    intro y
    by_cases hy : y < 0
    · rw [hVneg y hy]
    · have hy0 : 0 ≤ y := not_lt.mp hy
      rw [hV_of_nonneg y hy0]
      by_cases hq0 : q = 0
      · rw [if_pos hq0]; linarith
      · rw [if_neg hq0]
        exact mul_nonneg (Real.sqrt_nonneg _)
          ((Real.sinh_nonneg_iff).mpr (mul_nonneg (Real.sqrt_nonneg _) hy0))
  have hcontV : ContinuousOn V (Ici 0) := by
    by_cases hq0 : q = 0
    · refine ContinuousOn.congr (f := fun y : ℝ => 2 * y) ?_ ?_
      · exact (by fun_prop : Continuous fun y : ℝ => 2 * y).continuousOn
      · intro y hy
        rw [hV_of_nonneg y hy, if_pos hq0]
    · refine ContinuousOn.congr
        (f := fun y : ℝ => Real.sqrt (2 / q) * Real.sinh (Real.sqrt (2 * q) * y)) ?_ ?_
      · exact (by fun_prop : Continuous fun y : ℝ =>
          Real.sqrt (2 / q) * Real.sinh (Real.sqrt (2 * q) * y)).continuousOn
      · intro y hy
        rw [hV_of_nonneg y hy, if_neg hq0]
  -- Laplace transform of the candidate: integrability and value.
  have hLapV : ∀ β : ℝ, 0 ≤ β → Phi (fun β : ℝ => β ^ 2 / 2) q < β →
      IntegrableOn (fun y : ℝ => Real.exp (-β * y) * V y) (Ioi 0) volume ∧
      (∫ y in Ioi (0 : ℝ), Real.exp (-β * y) * V y ∂volume) =
        ((fun β : ℝ => β ^ 2 / 2) β - q)⁻¹ := by
    intro β hβ hβPhi
    rw [hPhi] at hβPhi
    have hcongr : ∀ y : ℝ, y ∈ Ioi (0 : ℝ) →
        Real.exp (-β * y) * V y =
          Real.exp (-β * y) * (if q = 0 then 2 * y
            else Real.sqrt (2 / q) * Real.sinh (Real.sqrt (2 * q) * y)) := by
      intro y hy
      rw [hV_of_nonneg y (le_of_lt hy)]
    by_cases hq0 : q = 0
    · -- q = 0 branch: integrand exp(-βy)·2y with β > 0.
      have hβpos : 0 < β := by
        have h0 : Real.sqrt (2 * q) = 0 := by rw [hq0]; simp
        rw [h0] at hβPhi; exact hβPhi
      have e1 : ∀ y : ℝ, Real.exp (-β * y) * (2 * y) =
          2 * (y ^ ((2 : ℝ) - 1) * Real.exp (-(β * y))) := by
        intro y
        rw [show (2 : ℝ) - 1 = (1 : ℝ) by norm_num, Real.rpow_one, neg_mul]
        ring
      have hintG : IntegrableOn (fun y : ℝ => Real.exp (-β * y) * (2 * y)) (Ioi 0) volume := by
        refine IntegrableOn.congr_fun
          ((integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := β)
            (by norm_num) (by norm_num) hβpos).const_mul 2) ?_ measurableSet_Ioi
        intro y hy
        show 2 * (y ^ (1 : ℝ) * Real.exp (-β * y ^ (1 : ℝ))) = Real.exp (-β * y) * (2 * y)
        rw [Real.rpow_one]
        ring
      have hvalG : (∫ y in Ioi (0 : ℝ), Real.exp (-β * y) * (2 * y) ∂volume) =
          ((fun β : ℝ => β ^ 2 / 2) β - q)⁻¹ := by
        have hG2 : Real.Gamma (2 : ℝ) = 1 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
            Real.Gamma_one, mul_one]
        have step1 : (∫ y in Ioi (0 : ℝ), Real.exp (-β * y) * (2 * y) ∂volume) =
            2 * ((1 / β) ^ (2 : ℝ) * Real.Gamma 2) := by
          rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ => e1 y), integral_const_mul,
            Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0 : ℝ) < 2 by norm_num) hβpos]
        rw [step1, hG2, mul_one]
        have hrw : (1 / β) ^ (2 : ℝ) = (1 / β) ^ 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hrw]
        show 2 * (1 / β) ^ 2 = (β ^ 2 / 2 - q)⁻¹
        rw [hq0]
        field_simp [hβpos.ne', pow_ne_zero 2 hβpos.ne']
        ring
      refine ⟨IntegrableOn.congr_fun hintG (fun y hy => ?_) measurableSet_Ioi,
        (setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)).trans hvalG⟩
      · show Real.exp (-β * y) * (2 * y) = Real.exp (-β * y) * V y
        rw [hcongr y hy, if_pos hq0]
      · show Real.exp (-β * y) * V y = Real.exp (-β * y) * (2 * y)
        rw [hcongr y hy, if_pos hq0]
    · -- q > 0 branch: sinh decomposition into two exponentials.
      have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      have hc : 0 < Real.sqrt (2 * q) := Real.sqrt_pos.mpr (by linarith)
      have hA : 0 < Real.sqrt (2 / q) := Real.sqrt_pos.mpr (by positivity)
      have hc2 : (Real.sqrt (2 * q)) ^ 2 = 2 * q := Real.sq_sqrt (by linarith)
      have hAc : Real.sqrt (2 / q) * Real.sqrt (2 * q) = 2 := by
        have h4 : (2 / q) * (2 * q) = (4 : ℝ) := by
          rw [div_mul_eq_mul_div, show 2 * (2 * q) = 4 * q by ring, mul_div_assoc,
            div_self hqpos.ne', mul_one]
        have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
          exact Real.sqrt_sq (by norm_num)
        rw [← Real.sqrt_mul (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq), h4, hsqrt4]
      have e2 : ∀ y : ℝ, Real.exp (-β * y) * (Real.sqrt (2 / q) * Real.sinh (Real.sqrt (2 * q) * y)) =
          (Real.sqrt (2 / q) / 2) * (Real.exp ((Real.sqrt (2 * q) - β) * y) -
            Real.exp ((-Real.sqrt (2 * q) - β) * y)) := by
        intro y
        rw [Real.sinh_eq]
        have h1 : Real.exp (-β * y) * Real.exp (Real.sqrt (2 * q) * y) =
            Real.exp ((Real.sqrt (2 * q) - β) * y) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-β * y) * Real.exp (-(Real.sqrt (2 * q) * y)) =
            Real.exp ((-Real.sqrt (2 * q) - β) * y) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← h1, ← h2]
        ring
      have hint1 : IntegrableOn (fun y : ℝ => Real.exp ((Real.sqrt (2 * q) - β) * y)) (Ioi 0) volume :=
        integrableOn_exp_mul_Ioi (by linarith) 0
      have hint2 : IntegrableOn (fun y : ℝ => Real.exp ((-Real.sqrt (2 * q) - β) * y)) (Ioi 0) volume :=
        integrableOn_exp_mul_Ioi (by linarith) 0
      have hintG : IntegrableOn
          (fun y : ℝ => Real.exp (-β * y) * (Real.sqrt (2 / q) * Real.sinh (Real.sqrt (2 * q) * y)))
          (Ioi 0) volume := by
        refine IntegrableOn.congr_fun ((hint1.sub hint2).const_mul (Real.sqrt (2 / q) / 2)) ?_
          measurableSet_Ioi
        intro y hy
        show (Real.sqrt (2 / q) / 2) * (Real.exp ((Real.sqrt (2 * q) - β) * y) -
            Real.exp ((-Real.sqrt (2 * q) - β) * y)) =
          Real.exp (-β * y) * (Real.sqrt (2 / q) * Real.sinh (Real.sqrt (2 * q) * y))
        exact (e2 y).symm
      have hvalG : (∫ y in Ioi (0 : ℝ),
            Real.exp (-β * y) * (Real.sqrt (2 / q) * Real.sinh (Real.sqrt (2 * q) * y)) ∂volume) =
          ((fun β : ℝ => β ^ 2 / 2) β - q)⁻¹ := by
        have i1 : (∫ y in Ioi (0 : ℝ), Real.exp ((Real.sqrt (2 * q) - β) * y) ∂volume) =
            1 / (β - Real.sqrt (2 * q)) := by
          rw [integral_exp_mul_Ioi (show Real.sqrt (2 * q) - β < 0 by linarith) 0]
          rw [mul_zero, Real.exp_zero,
            show β - Real.sqrt (2 * q) = -(Real.sqrt (2 * q) - β) by ring]
          simp only [div_neg, neg_div, neg_neg]
        have i2 : (∫ y in Ioi (0 : ℝ), Real.exp ((-Real.sqrt (2 * q) - β) * y) ∂volume) =
            1 / (β + Real.sqrt (2 * q)) := by
          rw [integral_exp_mul_Ioi (show -Real.sqrt (2 * q) - β < 0 by linarith) 0]
          rw [mul_zero, Real.exp_zero,
            show -Real.sqrt (2 * q) - β = -(β + Real.sqrt (2 * q)) by ring]
          simp only [div_neg, neg_div, neg_neg]
        have step1 : (∫ y in Ioi (0 : ℝ),
              Real.exp (-β * y) * (Real.sqrt (2 / q) * Real.sinh (Real.sqrt (2 * q) * y)) ∂volume) =
            (Real.sqrt (2 / q) / 2) * (1 / (β - Real.sqrt (2 * q)) - 1 / (β + Real.sqrt (2 * q))) := by
          rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ => e2 y), integral_const_mul,
            integral_sub hint1 hint2, i1, i2]
        rw [step1]
        have hprod : (0 : ℝ) < (β - Real.sqrt (2 * q)) * (β + Real.sqrt (2 * q)) :=
          mul_pos (by linarith) (by linarith)
        have hsq : β ^ 2 - 2 * q = (β - Real.sqrt (2 * q)) * (β + Real.sqrt (2 * q)) := by
          linear_combination hc2
        have hne3 : β ^ 2 - 2 * q ≠ 0 := by rw [hsq]; exact ne_of_gt hprod
        have hdiff2 : (1 / (β - Real.sqrt (2 * q)) - 1 / (β + Real.sqrt (2 * q))) =
            2 * Real.sqrt (2 * q) / ((β - Real.sqrt (2 * q)) * (β + Real.sqrt (2 * q))) := by
          rw [div_sub_div _ _ (sub_ne_zero.mpr (ne_of_gt hβPhi))
            (ne_of_gt (by positivity : (0 : ℝ) < β + Real.sqrt (2 * q))),
            show (1 : ℝ) * (β + Real.sqrt (2 * q)) - (β - Real.sqrt (2 * q)) * 1 =
              2 * Real.sqrt (2 * q) by ring]
        have htarget : (β ^ 2 / 2 - q)⁻¹ = 2 / (β ^ 2 - 2 * q) := by
          rw [eq_div_iff hne3, inv_mul_eq_iff_eq_mul₀ (by nlinarith [hprod, hsq])]
          ring
        rw [hdiff2, ← hsq]
        show (Real.sqrt (2 / q) / 2) * (2 * Real.sqrt (2 * q) / (β ^ 2 - 2 * q)) =
          ((fun β : ℝ => β ^ 2 / 2) β - q)⁻¹
        rw [show ((fun β : ℝ => β ^ 2 / 2) β - q)⁻¹ = (β ^ 2 / 2 - q)⁻¹ from rfl, htarget]
        simp only [← mul_div_assoc]
        congr 1
        calc (Real.sqrt (2 / q) / 2) * (2 * Real.sqrt (2 * q))
            = Real.sqrt (2 / q) * Real.sqrt (2 * q) := by ring
          _ = 2 := hAc
      refine ⟨IntegrableOn.congr_fun hintG (fun y hy => ?_) measurableSet_Ioi,
        (setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)).trans hvalG⟩
      · show Real.exp (-β * y) * (Real.sqrt (2 / q) * Real.sinh (Real.sqrt (2 * q) * y)) =
          Real.exp (-β * y) * V y
        rw [hcongr y hy, if_neg hq0]
      · show Real.exp (-β * y) * V y =
          Real.exp (-β * y) * (Real.sqrt (2 / q) * Real.sinh (Real.sqrt (2 * q) * y))
        rw [hcongr y hy, if_neg hq0]
  -- The given scale family supplies the same package for W q.
  have hWq : IsQScale (fun β : ℝ => β ^ 2 / 2) q (W q) := hW q hq
  rcases hWq with ⟨-, hnegW, hnonnegW, hcontW, -, hlapW⟩
  -- Laplace uniqueness: W q = V on (0, ∞).
  have hEqIoi : ∀ y : ℝ, 0 < y → W q y = V y := by
    refine AvramDividend.Classical.continuousOn_Ioi_eq_of_laplace_eq (W q) V
      (Phi (fun β : ℝ => β ^ 2 / 2) q) ?_ ?_ ?_ ?_ ?_
    · exact hcontW.mono Ioi_subset_Ici_self
    · exact hcontV.mono Ioi_subset_Ici_self
    · intro y _; exact hnonnegW y
    · intro y _; exact hVnonneg y
    · intro θ hθ
      have hθ0 : 0 ≤ θ := le_trans (by rw [hPhi]; exact Real.sqrt_nonneg _) hθ.le
      rcases hlapW θ hθ0 hθ with ⟨hiW, hvW⟩
      rcases hLapV θ hθ0 hθ with ⟨hiV, hvV⟩
      exact ⟨hiW, hiV, by rw [hvW, hvV]⟩
  -- Continuity on [0, ∞) extends the equality to 0.
  have hEq0 : W q 0 = V 0 := by
    have htend : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (nhdsWithin 0 (Ici 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
      filter_upwards with n
      simp only [mem_Ici]
      positivity
    have hcwW : Tendsto (W q) (nhdsWithin 0 (Ici 0)) (nhds (W q 0)) :=
      hcontW 0 (mem_Ici.mpr le_rfl)
    have hcwV : Tendsto V (nhdsWithin 0 (Ici 0)) (nhds (V 0)) :=
      hcontV 0 (mem_Ici.mpr le_rfl)
    have hlimW : Tendsto (fun n : ℕ => W q (1 / (n + 1))) atTop (nhds (W q 0)) :=
      hcwW.comp htend
    have hlimV : Tendsto (fun n : ℕ => V (1 / (n + 1))) atTop (nhds (V 0)) :=
      hcwV.comp htend
    have heq : (fun n : ℕ => W q (1 / (n + 1))) = (fun n : ℕ => V (1 / (n + 1))) := by
      funext n
      exact hEqIoi _ (by positivity)
    rw [heq] at hlimW
    exact tendsto_nhds_unique hlimW hlimV
  have hWV : W q = V := by
    funext y
    rcases lt_trichotomy y 0 with h | h | h
    · rw [hnegW y h, hVneg y h]
    · subst h; exact hEq0
    · exact hEqIoi y h
  -- Conclusions.
  refine ⟨?_, ?_⟩
  · rw [hWV]; exact hV_of_nonneg x hx
  · rw [hWV]
    show 1 + q * (∫ y in (0 : ℝ)..x, V y) = Real.cosh (Real.sqrt (2 * q) * x)
    by_cases hq0 : q = 0
    · have hint : (∫ y in (0 : ℝ)..x, V y) = ∫ y in (0 : ℝ)..x, (2 * y) := by
        refine intervalIntegral.integral_congr (fun y hy => ?_)
        have hy0 : 0 ≤ y := by
          have : y ∈ Set.Icc (0 : ℝ) x := by
            rwa [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ x)] at hy
          exact this.1
        rw [hV_of_nonneg y hy0, if_pos hq0]
      rw [hint]
      have hcalc : (∫ y in (0 : ℝ)..x, (2 * y)) = x ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
      rw [hcalc, hq0]
      simp
    · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      have hc : 0 < Real.sqrt (2 * q) := Real.sqrt_pos.mpr (by linarith)
      have hint : (∫ y in (0 : ℝ)..x, V y) =
          ∫ y in (0 : ℝ)..x, (Real.sqrt (2 / q) * Real.sinh (Real.sqrt (2 * q) * y)) := by
        refine intervalIntegral.integral_congr (fun y hy => ?_)
        have hy0 : 0 ≤ y := by
          have : y ∈ Set.Icc (0 : ℝ) x := by
            rwa [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ x)] at hy
          exact this.1
        rw [hV_of_nonneg y hy0, if_neg hq0]
      rw [hint]
      have hderiv : ∀ y : ℝ, HasDerivAt
          (fun t : ℝ => (Real.sqrt (2 / q) / Real.sqrt (2 * q)) * Real.cosh (Real.sqrt (2 * q) * t))
          (Real.sqrt (2 / q) * Real.sinh (Real.sqrt (2 * q) * y)) y := by
        intro y
        have hmul : HasDerivAt (fun t : ℝ => Real.sqrt (2 * q) * t) (Real.sqrt (2 * q)) y := by
          simpa using (hasDerivAt_id' y).const_mul (Real.sqrt (2 * q))
        have h1 : HasDerivAt (fun t : ℝ => Real.cosh (Real.sqrt (2 * q) * t))
            (Real.sinh (Real.sqrt (2 * q) * y) * Real.sqrt (2 * q)) y :=
          (Real.hasDerivAt_cosh (Real.sqrt (2 * q) * y)).comp y hmul
        have h2 := h1.const_mul (Real.sqrt (2 / q) / Real.sqrt (2 * q))
        have hder : (Real.sqrt (2 / q) / Real.sqrt (2 * q)) *
            (Real.sinh (Real.sqrt (2 * q) * y) * Real.sqrt (2 * q))
            = Real.sqrt (2 / q) * Real.sinh (Real.sqrt (2 * q) * y) := by
          rw [mul_comm (Real.sinh (Real.sqrt (2 * q) * y)) (Real.sqrt (2 * q)), ← mul_assoc,
            div_mul_cancel₀ _ hc.ne']
        rwa [hder] at h2
      have hInt : IntervalIntegrable
          (fun y : ℝ => Real.sqrt (2 / q) * Real.sinh (Real.sqrt (2 * q) * y)) volume 0 x :=
        (by fun_prop : Continuous fun y : ℝ =>
          Real.sqrt (2 / q) * Real.sinh (Real.sqrt (2 * q) * y)).intervalIntegrable 0 x
      have hFTC : (∫ y in (0 : ℝ)..x, (Real.sqrt (2 / q) * Real.sinh (Real.sqrt (2 * q) * y))) =
          (Real.sqrt (2 / q) / Real.sqrt (2 * q)) * Real.cosh (Real.sqrt (2 * q) * x) -
          (Real.sqrt (2 / q) / Real.sqrt (2 * q)) * Real.cosh (Real.sqrt (2 * q) * 0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y) hInt
      rw [hFTC]
      have hqc : q * (Real.sqrt (2 / q) / Real.sqrt (2 * q)) = 1 := by
        have hqA : q * Real.sqrt (2 / q) = Real.sqrt (2 * q) := by
          have hsq : (q * Real.sqrt (2 / q)) ^ 2 = (Real.sqrt (2 * q)) ^ 2 := by
            rw [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * q), mul_pow,
              Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / q)]
            field_simp [hqpos.ne']
          exact (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq
        rw [← mul_div_assoc, hqA, div_self hc.ne']
      have hcos0 : Real.cosh (Real.sqrt (2 * q) * (0 : ℝ)) = 1 := by simp
      rw [hcos0]
      calc 1 + q * ((Real.sqrt (2 / q) / Real.sqrt (2 * q)) * Real.cosh (Real.sqrt (2 * q) * x) -
            (Real.sqrt (2 / q) / Real.sqrt (2 * q)) * 1)
          = 1 + (q * (Real.sqrt (2 / q) / Real.sqrt (2 * q))) *
              (Real.cosh (Real.sqrt (2 * q) * x) - 1) := by ring
        _ = Real.cosh (Real.sqrt (2 * q) * x) := by
          rw [hqc, one_mul, add_comm (1 : ℝ) _, sub_add_cancel]
