-- Prove2me | solution 1 for AvramDividend.Classical.avram_bv_strict12_original_finite_cap_two_scale_cell_contact
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-07T10:53:31.008518+00:00
-- url     : https://prove2.me/submissions/395a5615-7698-44b5-86b8-70570306fed9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_a6.hex_4b.Thm_AvramDividend_Classical_avram_route_finite_t3_original_all_grid_B_nonpositive_ae
import Theorems.hex_8c.hex_8e.Thm_AvramDividend_Classical_avram_route_finite_t3_original_all_rows_positive_prejump_ae
import Theorems.hex_e6.hex_a0.Thm_AvramDividend_Classical_avram_route_finite_t3_original_finite_cap_two_scale_given_row_certificates
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/-- Reduce the original finite-cap two-scale witness to the true compensated
source after reusing independent source-exact countable AE row certificates. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 < T)
    (u : ℕ → ℕ → ℝ≥0)
    (hgrid : ∀ n, u n 0 = 0 ∧
      ((u n (n + 1) : ℝ) = T - T / ((n : ℝ) + 2)))
    (hmono : ∀ n i, i < n + 1 → u n i ≤ u n (i + 1))
    (huniform : ∀ n i, (u n i : ℝ) = T * (i : ℝ) / ((n : ℝ) + 2))
    (B : ℕ → Ω → ℝ)
    (hB : ∀ n ω,
      let Z : ℕ → ℝ := fun i => Function.leftLim
        (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n i)
      B n ω =
        (∑ i ∈ Finset.range (n + 1),
          if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧
              0 < Z i ∧ ENNReal.ofReal (Z i) < C then
            Real.exp (-(q * (u n i : ℝ))) *
              (X.generator w (Z i) - q * w (Z i)) *
              ((u n (i + 1) : ℝ) - (u n i : ℝ))
          else 0) +
        (let J : ℝ≥0 → ℝ := fun t =>
          ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
            Function.leftLim (fun z : ℝ≥0 => X.X z ω) v - X.X v ω
          else 0
         let R : ℝ≥0 → ℝ := fun t =>
           ((t : ℝ) * X.drift - X.X t ω) - J t
         ∑ i ∈ Finset.range (n + 1),
           (if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧
               0 < Z i ∧ ENNReal.ofReal (Z i) < C then
             Real.exp (-(q * (u n i : ℝ))) * deriv w (Z i)
           else 0) * (R (u n i) - R (u n (i + 1)))))
    (hFinite : C ≠ ⊤) :
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
    let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
    let F : ℕ → Ω → ℝ := fun n ω =>
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
        (if (S : ℝ≥0∞) < ruinTime X x D ω then
          Real.exp (-(q * T)) * w (riskProcess X x D S ω)
        else 0)
    ∃ (M ErrCell ErrContact : ℕ → ℕ → Ω → ℝ) (η : ℕ → ℝ),
      (∀ n, 0 < η n) ∧
      Tendsto η atTop (nhds (0 : ℝ)) ∧
      (∀ n k, Integrable (M n k) P ∧
        (∫ ω, M n k ω ∂P) = 0) ∧
      (∀ n k, Integrable (fun ω => max (ErrCell n k ω) 0) P) ∧
      (∀ n k, Integrable (fun ω => max (ErrContact n k ω) 0) P) ∧
      (∀ n k, ∀ᵐ ω ∂P,
        F n ω ≤ w x + (M n k ω + B n ω) +
          max (ErrCell n k ω) 0 + max (ErrContact n k ω) 0) ∧
      (∀ n (ε : ℝ), 0 < ε →
        ∃ k : ℕ,
          (∫ ω, max (ErrCell n k ω) 0 ∂P) +
            (∫ ω, max (ErrContact n k ω) 0 ∂P) ≤ η n + ε) := by
  have hAllB : ∀ᵐ ω ∂P, ∀ n : ℕ, B n ω ≤ 0 :=
    avram_route_finite_t3_original_all_grid_B_nonpositive_ae
      X hBV x C D w q hw_gen hw_grad u hmono B hB
  have hu : ∀ n i, 0 < u n (i + 1) := by
    intro n i
    have hreal : 0 < (u n (i + 1) : ℝ) := by
      rw [huniform]
      positivity
    exact_mod_cast hreal
  have hPre :=
    avram_route_finite_t3_original_all_rows_positive_prejump_ae
      X x D hD.1.1 u hu
  exact avram_route_finite_t3_original_finite_cap_two_scale_given_row_certificates
    X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
    hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
    T hT u hgrid hmono huniform B hB hAllB hPre hFinite
