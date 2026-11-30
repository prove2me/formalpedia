-- Prove2me | solution 2 for AvramDividend.Classical.avram_a19_uniform_original_physical_nonintegrable_error_witness
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-12T17:46:50.995192+00:00
-- url     : https://prove2.me/submissions/c97084a3-8d9b-4f81-9bef-70b8b5afe918
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_13.hex_06.Thm_AvramDividend_Classical_avram_a06_standard_unbounded_cofinal_spatial_band
import Theorems.hex_46.hex_dc.Thm_AvramDividend_Classical_avram_a06_original_BV_uniform_positive_error_scaled_cofinal_diagonal
import Theorems.hex_3d.hex_57.Thm_AvramDividend_Classical_avram_a06_original_BV_mesh_contact_remainder_ledger
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q) (w : ℝ
    → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0) (hw_neg : ∀ y < 0, w y = 0) (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0) (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y) (x : ℝ)
    (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C) (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D) (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t → (t : ℝ≥0∞) < ruinTime X x D ω → 0 ≤ w (riskProcess X x D
    t ω)) (hjump : ∀ ω (t : ℝ≥0), (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) → rightLimit D t ω - D t ω ≤ w (riskProcess X x D t ω) - w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 < T) (u : ℕ → ℕ → ℝ≥0) (hgrid : ∀ n, u n 0 = 0 ∧ ((u n (n + 1) : ℝ) = T - T / ((n : ℝ) + 2))) (hmono : ∀ n i, i < n + 1 → u n i ≤ u n (i + 1)) (huniform : ∀ n i, (u n
    i : ℝ) = T * (i : ℝ) / ((n : ℝ) + 2)) (B : ℕ → Ω → ℝ)
    (hB : ∀ n ω,
        let Z : ℕ → ℝ := fun i => Function.leftLim
          (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n i)
        B n ω =
          (∑ i ∈ Finset.range (n + 1), if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧ 0 < Z i ∧ ENNReal.ofReal (Z i) < C then Real.exp (-(q * (u n i : ℝ))) * (X.generator w (Z i) - q * w (Z i)) * ((u n (i + 1) :
          ℝ) - (u n i : ℝ)) else 0) +
          (let J : ℝ≥0 → ℝ := fun t => ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then Function.leftLim (fun z : ℝ≥0 => X.X z ω) v - X.X v ω else 0
           let R : ℝ≥0 → ℝ := fun t => ((t : ℝ) * X.drift - X.X t ω) - J t
           ∑ i ∈ Finset.range (n + 1), (if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧ 0 < Z i ∧ ENNReal.ofReal (Z i) < C then Real.exp (-(q * (u n i : ℝ))) * deriv w (Z i) else 0) * (R (u n i) - R (u n (i +
           1)))))    :
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
    let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
    let F : ℕ → Ω → ℝ := fun n ω =>
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
        (if (S : ℝ≥0∞) < ruinTime X x D ω then
          Real.exp (-(q * T)) * w (riskProcess X x D S ω)
        else 0)
    ∃ M Err : ℕ → Ω → ℝ, (∀ n, Integrable (M n) P ∧ (∫ ω, M n ω ∂P) = 0) ∧ (∀ n, AEStronglyMeasurable (fun ω => max (F n ω - (w x + (M n ω + B n ω))) 0) P) ∧ (∀ n, Integrable (fun ω => max (Err n ω) 0) P)
      ∧ Tendsto (fun n => ∫ ω, max (Err n ω) 0 ∂P) atTop (nhds (0 : ℝ)) ∧ (∀ n, ∀ᵐ ω ∂P, F n ω ≤ w x + (M n ω + B n ω) + max (Err n ω) 0) := by
  dsimp only
  let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
  let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
  let F : ℕ → Ω → ℝ := fun n ω =>
    (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
      (if (S : ℝ≥0∞) < ruinTime X x D ω then
        Real.exp (-(q * T)) * w (riskProcess X x D S ω)
      else 0)
  let G : ℕ → ℕ → Ω → ℝ := fun n k ω => if ∀ i < n + 1, (0 < Function.leftLim (fun r : ℝ≥0 => x + X.X r ω - rightLimit D r ω) (u n i) ∧ ENNReal.ofReal (Function.leftLim (fun r
    : ℝ≥0 => x + X.X r ω - rightLimit D r ω) (u n i)) < C) → Function.leftLim (fun r : ℝ≥0 => x + X.X r ω - rightLimit D r ω) (u n i) ∈ Icc (0 : ℝ) ((k : ℝ) + 1) then (0 : ℝ)
    else |X.drift| * (S : ℝ) + |(S : ℝ) * X.drift - X.X S ω|
  have hExh := avram_a06_standard_unbounded_cofinal_spatial_band C
  obtain ⟨κ, hMono, hAbove, hGI, hGLimit⟩ :=
    avram_a06_original_BV_uniform_positive_error_scaled_cofinal_diagonal
      X hX hBV x C D hD S u
      (fun _ => (0 : ℝ)) (fun k => ((k : ℝ) + 1)) hExh
  obtain ⟨M, Contact, hMI, hExcessMeas, hContactI,
      hContactLimit, hCash⟩ :=
    avram_a06_original_BV_mesh_contact_remainder_ledger
      X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump T hT
      u hgrid hmono huniform B hB κ hMono hAbove
  let Err : ℕ → Ω → ℝ := fun n ω =>
    ((n : ℝ) + 1) * max (G n (κ n) ω) 0 + max (Contact n ω) 0
  have hCellI (n : ℕ) : Integrable (fun ω => ((n : ℝ) + 1) * max (G n (κ n) ω) 0) P :=
    (hGI n).const_mul _
  have hErrNonneg (n : ℕ) (ω : Ω) : 0 ≤ Err n ω := by
    exact add_nonneg
      (mul_nonneg (by positivity) (le_max_right _ _))
      (le_max_right _ _)
  have hErrMax (n : ℕ) : (fun ω => max (Err n ω) 0) = Err n := by
    funext ω
    exact max_eq_left (hErrNonneg n ω)
  have hErrInt (n : ℕ) : Integrable (fun ω => max (Err n ω) 0) P := by
    rw [hErrMax n]
    exact (hCellI n).add (hContactI n)
  have hErrIntegral (n : ℕ) :
      (∫ ω, max (Err n ω) 0 ∂P) =
        ((n : ℝ) + 1) * (∫ ω, max (G n (κ n) ω) 0 ∂P) +
          (∫ ω, max (Contact n ω) 0 ∂P) := by
    rw [hErrMax n]
    change (∫ ω, ((n : ℝ) + 1) * max (G n (κ n) ω) 0 +
        max (Contact n ω) 0 ∂P) = _
    rw [integral_add (hCellI n) (hContactI n)]
    rw [integral_const_mul]
  have hErrLimit :
      Tendsto (fun n => ∫ ω, max (Err n ω) 0 ∂P)
        atTop (𝓝 (0 : ℝ)) := by
    simp_rw [hErrIntegral]
    simpa only [zero_add] using hGLimit.add hContactLimit
  have hBudget (n : ℕ) :
      ∀ᵐ ω ∂P, F n ω ≤
        w x + (M n ω + B n ω) + max (Err n ω) 0 := by
    filter_upwards [hCash n] with ω h
    have hBound : F n ω ≤
        w x + (M n ω + B n ω) + Err n ω := by
      dsimp only [Err]
      linarith
    simpa only [max_eq_left (hErrNonneg n ω)] using hBound
  exact ⟨M, Err, hMI, hExcessMeas, hErrInt,
    hErrLimit, hBudget⟩
