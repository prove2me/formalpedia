-- Prove2me | solution 1 for AvramDividend.Classical.avram_gb65_original_finitecap_quadratic_starting_condExp_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-11T12:40:05.380361+00:00
-- url     : https://prove2.me/submissions/96aa9488-59a0-4091-a56b-abab5d3dcbfd

import Mathlib
import Theorems.hex_be.hex_8d.Thm_AvramDividend_Classical_avram_gb61_original_finitecap_quadratic_cell_memLp_two
import Theorems.hex_9c.hex_5e.Thm_AvramDividend_Classical_avram_gb66_filtered_predictable_multiplier_condExp_zero
import Theorems.hex_81.hex_85.Thm_AvramDividend_Classical_avram_gb67_original_finitecap_predictable_H_filtered_measurable
import Theorems.hex_58.hex_ee.Thm_AvramDividend_Classical_avram_wave6_03_original_rightCont_gaussian_deterministic_quadratic_residual_condExp_zero
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Topology
noncomputable section

/-- Gaussian centred-square conditional noise with original predictable weight. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν = 0) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hFiniteCap : C ≠ ⊤)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτmeas : Measurable (fun ω => (τ ω : ℝ)))
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (σ : ℕ → Ω → ℝ≥0)
    (hσstop : ∀ k, IsStoppingTime 𝓕.rightCont
      (fun ω => (σ k ω : WithTop ℝ≥0)))
    (hσle : ∀ k ω, σ k ω ≤ τ ω) :
    ∀ k (ρ : Ω → ℝ≥0)
      (hρstop : IsStoppingTime 𝓕.rightCont
        (fun ω => (ρ ω : WithTop ℝ≥0)))
      (hρle : ∀ ω, ρ ω ≤ σ k ω)
      (δ : ℝ) (hδ : 0 < δ)
      (hFloor : ∀ ω (t : ℝ≥0), 0 < t → t < ρ ω →
        δ ≤ riskProcess X x D t ω)
      (A : Set Ω), MeasurableSet[𝓕.rightCont 0] A →
    ∀ (j : ℕ),
      let U : ℕ → ℕ → Ω → ℝ := fun m i ω =>
        let Δ : ℝ≥0 := (n : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)
        let s : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * Δ
        let a : ℝ := δ / 2
        let b : ℝ := C.toReal *
          (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ))
        let Y : ℕ → Ω → ℝ := fun i η =>
          x + X.X (s i) η - rightLimit D (s i) η
        let Z : ℕ → Ω → ℝ := fun i η =>
          X.X (s i + Δ) η - X.X (s i) η - (Δ : ℝ) * X.c
        let G : ℕ → Ω → ℝ := fun i η =>
          if s i < ρ η then Real.exp (-(q * (s i : ℝ))) *
            (if Y i η ∈ Icc a b then deriv w (Y i η) else 1)
          else 0
        let H : ℕ → Ω → ℝ := fun i η =>
          if s i < ρ η then (1 / 2 : ℝ) *
            Real.exp (-(q * (s i : ℝ))) *
            (if Y i η ∈ Icc a b then iteratedDeriv 2 w (Y i η) else 0)
          else 0
        H i ω * (Z i ω ^ 2 - (Δ : ℝ) * X.σ ^ 2)
      ∀ m : ℕ, ∀ i : ℕ, i ≤ m →
        let Δ : ℝ≥0 := (n : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)
        P[U m i | 𝓕.rightCont ((i : ℝ≥0) * Δ)] =ᵐ[P]
          (fun _ => 0) := by
  intro k ρ hρstop hρle δ hδ hFloor A hA j U m i hi
  letI : IsProbabilityMeasure P := X.isProbability
  let Δ : ℝ≥0 := (n : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)
  let s : ℝ≥0 := (i : ℝ≥0) * Δ
  let a : ℝ := δ / 2
  let b : ℝ := C.toReal * (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ))
  let Y : Ω → ℝ := fun ω => x + X.X s ω - rightLimit D s ω
  let H : Ω → ℝ := fun ω => if s < ρ ω then
    (1 / 2 : ℝ) * Real.exp (-(q * (s : ℝ))) *
      (if Y ω ∈ Icc a b then iteratedDeriv 2 w (Y ω) else 0)
    else 0
  let Q : Ω → ℝ := fun ω =>
    (X.X (s + Δ) ω - X.X s ω - (Δ : ℝ) * X.c) ^ 2 - (Δ : ℝ) * X.σ ^ 2
  have hHs : StronglyMeasurable[𝓕.rightCont s] H :=
    avram_gb67_original_finitecap_predictable_H_filtered_measurable
      X hX hBV hν q hq w C hC hFiniteCap hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad
      x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop σ hσstop hσle k ρ hρstop hρle δ hδ hFloor A hA j m i hi
  have hfin : i ∈ Finset.range (m + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi)
  have hU2 : MemLp (U m i) 2 P :=
    avram_gb61_original_finitecap_quadratic_cell_memLp_two
      X hX hBV hν q hq w C hC hFiniteCap hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad
      x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop σ hσstop hσle k ρ hρstop hρle δ hδ hFloor A hA j m i hfin
  have hU1 : Integrable (U m i) P := hU2.integrable (by norm_num)
  have hHQ : Integrable (fun ω => H ω * Q ω) P := by
    convert hU1 using 1
  have hst : s ≤ s + Δ := le_add_of_nonneg_right (by positivity)
  obtain ⟨hQint, hQzero⟩ :=
    avram_wave6_03_original_rightCont_gaussian_deterministic_quadratic_residual_condExp_zero
      X hν s (s + Δ) hst
  have hcast : ((s + Δ : ℝ≥0) : ℝ) - (s : ℝ) = (Δ : ℝ) := by simp
  have hQint' : Integrable Q P := by simpa only [Q, hcast] using hQint
  have hQzero' : P[Q | 𝓕.rightCont s] =ᵐ[P] (fun _ => 0) := by simpa only [Q, hcast] using hQzero
  have hout :=
    avram_gb66_filtered_predictable_multiplier_condExp_zero
      (𝓕.rightCont s) H Q hHs hHQ hQint' hQzero'
  exact hout
