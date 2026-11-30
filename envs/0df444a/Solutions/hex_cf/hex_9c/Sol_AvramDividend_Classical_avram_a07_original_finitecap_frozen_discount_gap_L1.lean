-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_original_finitecap_frozen_discount_gap_L1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:21:36.698799+00:00
-- url     : https://prove2.me/submissions/c200c1e7-b0b9-4c46-8ae3-66c2f6a95735

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_94.hex_6d.Thm_AvramDividend_Classical_avram_a07_original_finitecap_frozen_allmesh_integrable
import Theorems.hex_da.hex_8b.Thm_AvramDividend_Classical_avram_a07_original_finitecap_frozen_discount_gap_expected_upper
import Theorems.hex_af.hex_63.Thm_AvramDividend_Classical_avram_a07_finitecap_jump_clipped_driver_mesh_eventual_integrable

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal

noncomputable section
open Filter

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν ≠ 0) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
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
    (hFinite : C ≠ ⊤) :
  let V : ℝ → ℝ := fun z => if z ≤ C.toReal then w z else w C.toReal + (z - C.toReal)
  let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
  let dPaid : ℝ≥0 → Ω → ℝ := fun t ω =>
    if t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω then rightLimit D t ω else D t ω
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => x + X.X t ω - dPaid t ω
  let Δ : ℕ → ℝ≥0 := fun m => (n : ℝ≥0) / ((m : ℝ≥0) + 1)
  let g : ℕ → ℕ → Ω → ℝ≥0 := fun m i ω => min ((i : ℝ≥0) * Δ m) (τ ω)
  let cell : ℝ≥0 → ℝ≥0 → Ω → ℝ := fun s t ω =>
    (E t - E s) * V (Y t ω) +
      E s * (V (x + X.X t ω - dPaid s ω) - V (Y s ω))
  let Source : ℕ → Ω → ℝ := fun m ω => ∑ i ∈ Finset.range (m + 1),
    cell (g m i ω) (g m (i + 1) ω) ω
  let Frozen : ℕ → Ω → ℝ := fun m ω => ∑ i ∈ Finset.range (m + 1),
    (E (g m (i + 1) ω) * V (x + X.X (g m (i + 1) ω) ω -
      dPaid (g m i ω) ω) - E (g m i ω) * V (Y (g m i ω) ω))
  let Gap : ℕ → Ω → ℝ := fun m ω => Source m ω - Frozen m ω
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    Integrable (Frozen m) P ∧ Integrable (Gap m) P ∧
    (∫ ω, Gap m ω ∂P) ≤ ε := by

  classical
  intro V E dPaid Y Δ g cell Source Frozen Gap ε hε
  obtain ⟨N₁, h₁⟩ := AvramDividend.Classical.avram_a07_finitecap_jump_clipped_driver_mesh_eventual_integrable
    X hX hBV hν q hq w C hC hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop hFinite
  have h₂ := AvramDividend.Classical.avram_a07_original_finitecap_frozen_allmesh_integrable
    X hX hBV hν q hq w C hC hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop hFinite
  obtain ⟨N₃, h₃⟩ := AvramDividend.Classical.avram_a07_original_finitecap_frozen_discount_gap_expected_upper
    X hX hBV hν q hq w C hC hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop hFinite ε hε
  refine ⟨max N₁ N₃, ?_⟩
  intro m hm
  have hs : Integrable (Source m) P := h₁ m (le_trans (le_max_left _ _) hm)
  have hf : Integrable (Frozen m) P := h₂ m
  exact ⟨hf, hs.sub hf, h₃ m (le_trans (le_max_right _ _) hm)⟩
