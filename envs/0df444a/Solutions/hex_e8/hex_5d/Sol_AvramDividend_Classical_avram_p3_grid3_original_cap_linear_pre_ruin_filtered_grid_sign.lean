-- Prove2me | solution 1 for AvramDividend.Classical.avram_p3_grid3_original_cap_linear_pre_ruin_filtered_grid_sign
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-05T18:12:15.617901+00:00
-- url     : https://prove2.me/submissions/df96635f-35d1-4cec-95c9-78c121b65935

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_7c.hex_38.Thm_AvramDividend_Classical_avram_p3_c_bvchain_public_original_anycap_discounted_cell_nonpos
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal Classical
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (w : ℝ → ℝ) (hw_cont : ContinuousOn w (Ici 0))
    (hw_smooth : ContDiffOn ℝ 1 w
      {z : ℝ | 0 < z ∧ ENNReal.ofReal z < C})
    (hw_grad : ∀ z : ℝ, 0 < z →
      ENNReal.ofReal z < C → 1 ≤ deriv w z)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (ω : Ω) (q : ℝ) (hq : 0 ≤ q)
    (u : ℕ → ℝ≥0) (n : ℕ) (hu : Monotone u) :
    let V : ℝ → ℝ := fun z =>
      if C = ⊤ then w z
      else if z ≤ C.toReal then w z else w C.toReal + (z - C.toReal)
    let cell : ℕ → ℝ := fun i =>
      (∫⁻ t in Ioc ((u i : ℝ≥0) : ℝ) ((u (i + 1) : ℝ≥0) : ℝ),
        ENNReal.ofReal (Real.exp (-(q * t)))
          ∂(dividendMeasure D ω)).toReal +
      Real.exp (-(q * (u i : ℝ))) *
        (V (x + X.X (u (i + 1)) ω - rightLimit D (u (i + 1)) ω) -
          V (x + X.X (u (i + 1)) ω - rightLimit D (u i) ω))
    (∑ i ∈ (Finset.range n).filter (fun i =>
      u (i + 1) = 0 ∨
        (u (i + 1) : ℝ≥0∞) < ruinTime X x D ω), cell i) ≤ 0 := by
  classical
  let V : ℝ → ℝ := fun z =>
    if C = ⊤ then w z else
    if z ≤ C.toReal then w z else w C.toReal + (z - C.toReal)
  have hVtop : C = ⊤ → ∀ z : ℝ, V z = w z := by
    intro htop z
    simp [V, htop]
  have hVfinite : C ≠ ⊤ → ∀ z : ℝ,
      V z = if z ≤ C.toReal then w z
        else w C.toReal + (z - C.toReal) := by
    intro hnot z
    simp [V, hnot]
  apply Finset.sum_nonpos
  intro i hi
  have hpre :
      u (i + 1) = 0 ∨
        (u (i + 1) : ℝ≥0∞) < ruinTime X x D ω :=
    (Finset.mem_filter.mp hi).2
  exact avram_p3_c_bvchain_public_original_anycap_discounted_cell_nonpos
    X x C hC w V hw_cont hw_smooth hw_grad hVtop hVfinite
    D hD ω q hq (u i) (u (i + 1))
    (hu (Nat.le_succ i)) hpre
