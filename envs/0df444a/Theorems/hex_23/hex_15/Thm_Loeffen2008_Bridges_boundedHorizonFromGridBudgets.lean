-- Prove2me | Theorems.hex_23.hex_15.Thm_Loeffen2008_Bridges_boundedHorizonFromGridBudgets
-- name    : Loeffen2008.Bridges.boundedHorizonFromGridBudgets
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:57:17.678059+00:00
-- url     : https://prove2.me/theorems/2315f4f7-f760-54ed-9cad-9d8e347dce09
-- title:
--   Finite-horizon measurable dividend majorant from finite-grid budgets
-- statement:
--   Use the inner time-cell estimate, the initial dividend atom, and Fatou first as the grid shrinks and then as the reserve cap increases to bound bounded-horizon cash.
-- source:
--   Loeffen (2008), Lemma 4; https://arxiv.org/abs/0811.1862

import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false
universe u

theorem Loeffen2008.Bridges.boundedHorizonFromGridBudgets {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x δ : ℝ) (hq : 0 ≤ q) (T : ℝ≥0) (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissible X x D)
    (hRad : Adapted 𝓕 (rightLimit D))
    (hRuin : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ruinTime X x D ω})
    (α C : ℝ≥0∞) (hα : α ≠ ⊤)
    (h : ℕ → ℝ) (htend : Tendsto h atTop (𝓝 0)) (u : ℕ → ℕ → ℝ≥0) (n : ℕ → ℕ)
    (hu : ∀ k, Monotone (u k)) (hu0 : ∀ k, u k 0 = 0) (hend : ∀ k, u k (n k) = T)
    (hmesh : ∀ k i, i < n k → (u k (i+1):ℝ) ≤ (u k i:ℝ)+h k)
    (hGrid : ∀ B ≥ x+δ, ∀ᶠ k in atTop,
      (∫⁻ ω, α*ENNReal.ofReal (rightLimit D 0 ω) + ∑ i ∈ Finset.range (n k),
        if (∀ j ≤ i+1, (u k j : ℝ≥0∞) < ruinTime X x D ω ∧ x+δ+X.X (u k j) ω ≤ B) then
          ENNReal.ofReal (Real.exp (-(q*(u k (i+1):ℝ))))*
            (α*ENNReal.ofReal (rightLimit D (u k (i+1)) ω-rightLimit D (u k i) ω)) else 0 ∂P) ≤ C) :
    ∃ U : Ω → ℝ≥0∞, Measurable U ∧
      (∀ ω, α*ENNReal.ofReal (rightLimit D 0 ω) +
        α*(∫⁻ s in {s | 0<s ∧ s ≤ (T:ℝ) ∧ ENNReal.ofReal s < ruinTime X x D ω},
          ENNReal.ofReal (Real.exp (-(q*s))) ∂(dividendMeasure D ω)) ≤ U ω) ∧
      (∫⁻ ω, U ω ∂P) ≤ C := by sorry
