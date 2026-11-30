-- Prove2me | solution 1 for AvramDividend.Classical.avram_jump6_B_original_anycap_strict_each_grid_caplinear_signed_cash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-18T22:24:01.557783+00:00
-- url     : https://prove2.me/submissions/adfe41ec-db44-4e95-b82d-63fd5df65a05

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_a0.hex_40.Thm_AvramDividend_Classical_avram_jump6_B_original_canonical_strict_preruin_stieltjes_discount_cash
import Theorems.hex_d2.hex_93.Thm_AvramDividend_Classical_avram_jump6_B_original_finite_cash_signed_source_from_true_stieltjes_envelope
import Theorems.hex_86.hex_56.Thm_AvramDividend_Classical_avram_jump6_B_original_canonical_discount_error_finite_and_vanishing
import Theorems.hex_3e.hex_e8.Thm_AvramDividend_Classical_avram_jump6_B_original_anycap_initial_caplinear_postvalue_budget
import Theorems.hex_51.hex_3a.Thm_AvramDividend_Classical_avram_jump6_B_original_anycap_canonical_clipped_cell_V_drop_nonnegative
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (C : ℝ≥0∞) (hC : 0 < C)
    (q : ℝ) (hq : 0 ≤ q) (w V : ℝ → ℝ)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_smooth : ContDiffOn ℝ 1 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      1 ≤ deriv w y)
    (hVtop : C = ⊤ → ∀ y : ℝ, V y = w y)
    (hVfinite : C ≠ ⊤ → ∀ y : ℝ,
      V y = if y ≤ C.toReal then w y else w C.toReal + (y - C.toReal))
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (ω : Ω) (t : ℝ≥0)
    (hStrict : (t : ℝ≥0∞) < ruinTime X x D ω)
    (n : ℕ) (ht : t ≤ (n : ℝ≥0)) :
    let v : ℕ → ℕ → ℝ≥0 := fun j i =>
      min ((i : ℝ≥0) / ((j + 1 : ℕ) : ℝ≥0)) t
    let m : ℕ → ℕ := fun j => (n + 1) * (j + 1)
    let Cash : ℝ≥0∞ :=
      ∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (t : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)
    let Err : ℕ → ℝ≥0∞ := fun j =>
      ENNReal.ofReal (q * ((1 : ℝ) / ((j : ℝ) + 1))) *
        dividendMeasure D ω (Ioc (0 : ℝ) (t : ℝ))
    ∀ j, Cash.toReal + (V (x - rightLimit D 0 ω) - V x) -
      (∑ i ∈ Finset.range (m j),
        Real.exp (-(q * (v j (i + 1) : ℝ))) *
        (V (x + X.X (v j (i + 1)) ω - rightLimit D (v j i) ω) -
          V (x + X.X (v j (i + 1)) ω - rightLimit D (v j (i + 1)) ω)))
      ≤ (Err j).toReal := by
  intro v m Cash Err j
  have hSt :=
    avram_jump6_B_original_canonical_strict_preruin_stieltjes_discount_cash
      X x C hC q hq w V hw_cont hw_smooth hw_grad
      hVtop hVfinite D hD ω (fun _ => t) t (le_refl _) hStrict n ht
  dsimp only at hSt
  let E : ℕ → ℕ → ℝ := fun j i => Real.exp (-(q * (v j (i + 1) : ℝ)))
  let H : ℕ → ℕ → ℝ := fun j i =>
    V (x + X.X (v j (i + 1)) ω - rightLimit D (v j i) ω) -
      V (x + X.X (v j (i + 1)) ω - rightLimit D (v j (i + 1)) ω)
  have hCash :
      Cash ≤ ENNReal.ofReal (rightLimit D 0 ω) +
        (∑ i ∈ Finset.range (m j),
          ENNReal.ofReal (E j i) * ENNReal.ofReal (H j i)) + Err j := by
    simpa only [Cash, E, H, Err, v, m, mul_zero, neg_zero,
      Real.exp_zero, ENNReal.ofReal_one, mul_one, add_assoc] using hSt.1 j
  have hErr : Err j ≠ ⊤ :=
    (avram_jump6_B_original_canonical_discount_error_finite_and_vanishing
      D hD.1.1 ω t q hq).1 j
  have hD0 : 0 ≤ rightLimit D 0 ω := by
    have h := dividendStrategy_le_rightLimit D hD.1.1 ω 0
    simpa only [hD.1.1.1 ω] using h
  have hInit := avram_jump6_B_original_anycap_initial_caplinear_postvalue_budget
    X x C hC w V hw_cont hw_smooth hw_grad hVtop hVfinite D hD ω
  have hReal :=
    avram_jump6_B_original_finite_cash_signed_source_from_true_stieltjes_envelope
      (Finset.range (m j)) (rightLimit D 0 ω) (V x)
      (V (x - rightLimit D 0 ω)) (E j) (H j) Cash (Err j)
      hD0 (by intro i hi; exact le_of_lt (Real.exp_pos _))
      (by
        intro i hi
        simpa only [H, v] using
          (avram_jump6_B_original_anycap_canonical_clipped_cell_V_drop_nonnegative
            X x C hC w V hw_cont hw_smooth hw_grad hVtop hVfinite
            D hD ω t hStrict j i))
      hInit hErr hCash
  exact hReal
