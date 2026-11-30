-- Prove2me | solution 1 for AvramDividend.Classical.avram_pj_workerC_original_randomclock_HJB_three_component_signed_expected_budget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-20T10:26:08.265417+00:00
-- url     : https://prove2.me/submissions/5c9ecdb5-a532-4433-a0d1-0df0565540c9

import Mathlib
import Theorems.hex_c7.hex_5d.Thm_AvramDividend_Classical_avram_pj_workerC_original_randomclock_paymentTimes_expected_full_Levy_source
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_c7.hex_5d.Thm_AvramDividend_Classical_avram_pj_workerC_original_randomclock_paymentTimes_expected_full_Levy_source
import Theorems.hex_bf.hex_e4.Thm_AvramDividend_Classical_avram_wave6_06_original_zero_or_strict_preruin_random_clock_paymentTimes_eq_Icc
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (q : ℝ) (hq : 0 ≤ q) (w V : ℝ → ℝ)
    (hw0 : 0 ≤ w 0)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ z : ℝ, z < 0 → w z = 0)
    (hw_smooth : ContDiffOn ℝ 1 w
      {z : ℝ | 0 < z ∧ ENNReal.ofReal z < C})
    (hw_grad : ∀ z : ℝ, 0 < z → ENNReal.ofReal z < C →
      1 ≤ deriv w z)
    (hVtop : C = ⊤ → ∀ z : ℝ, V z = w z)
    (hVfinite : C ≠ ⊤ → ∀ z : ℝ,
      V z = if z ≤ C.toReal then w z
        else w C.toReal + (z - C.toReal))
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (ρ : Ω → ℝ≥0) (m : ℕ) (A : Set Ω)
    (hA : MeasurableSet A)
    (hSurvive : ∀ ω ∈ A, (ρ ω : ℝ≥0∞) < ruinTime X x D ω)
    (Reward Source : Ω → ℝ)
    (hReward : ∀ ω, Reward ω =
      Real.exp (-(q * (ρ ω : ℝ))) *
        w (x + X.X (ρ ω) ω - rightLimit D (ρ ω) ω) +
      (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (ρ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal)
    (hSource : ∀ ω, Source ω =
      let u : ℕ → ℝ≥0 := fun i =>
        min (((i : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)) * ρ ω) (ρ ω)
      let E : ℝ≥0 → ℝ := fun s => Real.exp (-(q * (s : ℝ)))
      let Y : ℝ≥0 → ℝ := fun s => x + X.X s ω - rightLimit D s ω
      let Z : ℕ → ℝ := fun i =>
        x + X.X (u (i + 1)) ω - rightLimit D (u i) ω
      ∑ i ∈ Finset.range (m + 1),
        ((E (u (i + 1)) - E (u i)) * V (Y (u (i + 1))) +
          E (u i) * (V (Z i) - V (Y (u i)))))
    (hRewardI : Integrable Reward (P.restrict A))
    (hSourceI : Integrable Source (P.restrict A))
    (M N R : Ω → ℝ)
    (hMI : Integrable M (P.restrict A))
    (hNI : Integrable N (P.restrict A))
    (hRI : Integrable R (P.restrict A))
    (hDom : ∀ᵐ ω ∂(P.restrict A),
      Source ω ≤ (M ω + N ω) + R ω)
    (hMzero : (∫ ω in A, M ω ∂P) = 0)
    (hNneg : (∫ ω in A, N ω ∂P) ≤ 0)
    (ε : ℝ) (hRsmall : (∫ ω in A, R ω ∂P) ≤ ε) :
    (∫ ω in A, Reward ω ∂P) ≤ w x * (P A).toReal + ε := by
  classical
  have hAllI : Integrable (fun ω => (M ω + N ω) + R ω) (P.restrict A) :=
    (hMI.add hNI).add hRI
  have hSourceMean : (∫ ω in A, Source ω ∂P) ≤ ε := by
    calc
      (∫ ω in A, Source ω ∂P) ≤
          (∫ ω in A, (M ω + N ω) + R ω ∂P) :=
        integral_mono_ae hSourceI hAllI hDom
      _ = (∫ ω in A, M ω + N ω ∂P) +
            (∫ ω in A, R ω ∂P) := by
          simpa only [Pi.add_apply] using (integral_add (hMI.add hNI) hRI)
      _ = (∫ ω in A, M ω ∂P) +
            (∫ ω in A, N ω ∂P) +
            (∫ ω in A, R ω ∂P) := by
          have hMN : (∫ ω in A, M ω + N ω ∂P) =
              (∫ ω in A, M ω ∂P) + (∫ ω in A, N ω ∂P) := by
            simpa only [Pi.add_apply] using (integral_add hMI hNI)
          rw [hMN]
      _ ≤ ε := by linarith
  exact AvramDividend.Classical.avram_pj_workerC_original_randomclock_paymentTimes_expected_full_Levy_source
    X x C hC hx hxc q hq w V hw0 hw_cont hw_neg hw_smooth hw_grad
    hVtop hVfinite D hD ρ m A hA hSurvive Reward Source hReward
    hSource hRewardI hSourceI ε hSourceMean
