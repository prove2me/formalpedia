-- Prove2me | solution 1 for AvramDividend.Classical.avram_gaussianB_L2_mesh_cauchy_means_original_fixedband_cash_budget_false
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-18T00:30:07.890977+00:00
-- url     : https://prove2.me/submissions/9aa32a09-a5e2-4da3-98c8-4f77d34bc931

import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_62.hex_1b.Thm_AvramDividend_Classical_avram_gaussianB_positive_event_stopped_GH_L1_refutes_fixedband_cash
import Theorems.hex_f8.hex_ea.Thm_AvramDividend_Classical_avram_gb36_L2_cauchy_eventwise_centred_L1_limit
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory AvramDividend.Classical Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
/-- Original stopped Gaussian cash contradiction reduced to a concrete L2-Cauchy mesh. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (A : Set Ω) (hA : MeasurableSet A)
    (hPos : 0 < P A)
    (m0 : ℕ) (T : ℝ≥0) (s : ℕ → ℕ → ℝ≥0)
    (Δ : ℕ → ℝ≥0)
    (hs : ∀ m, Monotone (s m))
    (hs0 : ∀ m, s m 0 = 0)
    (hstep : ∀ m i, s m (i + 1) = s m i + Δ m)
    (hX0 : ∀ ω, X.X 0 ω = 0)
    (q ε a : ℝ) (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (hεExact : ε = (1 / 4000 : ℝ))
    (w : ℝ → ℝ)
    (B : Ω → ℝ≥0 → ℝ)
    (hT : T ≤ (1 / 1000 : ℝ≥0))
    (hSource : ∀ ω, ω ∈ A → ∀ s : ℝ≥0,
      s ≤ (1 / 1000 : ℝ≥0) →
      X.X s ω = B ω s + 2 * (s : ℝ))
    (hCentered : ∀ ω, ω ∈ A → ∀ s : ℝ≥0,
      s ≤ (1 / 1000 : ℝ≥0) →
      |B ω s| ≤ (1 / 4000 : ℝ))
    (hLongSource : ∀ ω, ω ∈ A → ∀ u : ℝ≥0,
      u ≤ (17 / 16000 : ℝ≥0) →
      X.X u ω = B ω u + 2 * (u : ℝ))
    (hLongCentered : ∀ ω, ω ∈ A → ∀ u : ℝ≥0,
      u ≤ (17 / 16000 : ℝ≥0) →
      |B ω u| ≤ (1 / 4000 : ℝ))
    (hc : X.c = (2 : ℝ))
    (n : ℕ)
    (hUniform : ∀ m, Δ m =
      (n : ℝ≥0) / ((m : ℝ≥0) + 1))
    (hM0 : 16000 * n ≤ m0 + 1)
    (hεbound : (1 / 4000 : ℝ) ≤ ε)
    (v : ℕ → ℕ → ℝ) (M : ℕ → Ω → ℝ)
    (hMdef : ∀ m ω, ω ∈ A →
      let Y : ℕ → ℝ := fun i =>
        (1 / 8 : ℝ) + X.X (s m i) ω -
          rightLimit (barrierStrategy X (1 / 8 : ℝ) (1 / 8 : ℝ))
            (s m i) ω
      let Z : ℕ → ℝ := fun i =>
        X.X (s m (i + 1)) ω - X.X (s m i) ω -
          ((s m (i + 1) : ℝ) - (s m i : ℝ)) * X.c
      M m ω = (Finset.range (m + 1)).sum (fun i =>
        (if s m i < T then Real.exp (-(q * (s m i : ℝ))) *
          (if Y i ∈ Icc a (5 / 44 : ℝ) then deriv w (Y i) else 1)
        else 0) * Z i +
        (if s m i < T then (1 / 2 : ℝ) *
          Real.exp (-(q * (s m i : ℝ))) *
          (if Y i ∈ Icc a (5 / 44 : ℝ) then
            iteratedDeriv 2 w (Y i) else 0)
        else 0) * (Z i ^ 2 - v m i)))
    (hMI : ∀ m, Integrable (M m) (P.restrict A))
    (hMLp : ∀ m, MemLp (M m) 2 P)
    (hL2Cauchy : Tendsto (fun nm : ℕ × ℕ =>
      eLpNorm (M nm.1 - M nm.2) 2 P)
      atTop (𝓝 (0 : ℝ≥0∞)))
    (hMean : Tendsto (fun m => ∫ ω in A, M m ω ∂P)
      atTop (𝓝 (0 : ℝ)))
    (hBudget : ∀ N : Ω → ℝ,
      Integrable N P →
      Tendsto (fun m => ∫ ω in A, |N ω - M m ω| ∂P)
        atTop (𝓝 (0 : ℝ)) →
∀ᵐ ω ∂(P.restrict A), Real.exp (-(1 / 100000 : ℝ)) *
        (2 * (riskProcess X (1 / 8 : ℝ) (barrierStrategy X (1 / 8 : ℝ) (1 / 8 : ℝ)) (1 / 1000 : ℝ≥0) ω) - 4 * (riskProcess X (1 / 8 : ℝ) (barrierStrategy X (1 / 8 : ℝ) (1 / 8 : ℝ)) (1 / 1000 : ℝ≥0) ω) ^ 2) +
      (∫⁻ t in paymentTimes
      (ruinTime X (1 / 8 : ℝ) (barrierStrategy X (1 / 8 : ℝ) (1 / 8 : ℝ)) ω) ∩ Iio ((1 / 1000 : ℝ≥0) : ℝ),
      ENNReal.ofReal (Real.exp (-((1 / 100 : ℝ) * t)))
        ∂(dividendMeasure (barrierStrategy X (1 / 8 : ℝ) (1 / 8 : ℝ)) ω)).toReal - (3 / 16 : ℝ) ≤ N ω + (1 / 1936 : ℝ)) :
    False := by
  obtain ⟨N, hNInt, _hMeanN, hNL1⟩ :=
    avram_gb36_L2_cauchy_eventwise_centred_L1_limit
      P A M hMLp hL2Cauchy hMean
  have hNIA : Integrable N (P.restrict A) := hNInt.integrableOn
  exact avram_gaussianB_positive_event_stopped_GH_L1_refutes_fixedband_cash
    X A hA hPos m0 T s Δ hs hs0 hstep hX0
    q ε a hq hε hεExact w B hT hSource hCentered
    hLongSource hLongCentered hc n hUniform hM0 hεbound
    v M hMdef N hNIA hMI hNL1 (hBudget N hNInt hNL1)
