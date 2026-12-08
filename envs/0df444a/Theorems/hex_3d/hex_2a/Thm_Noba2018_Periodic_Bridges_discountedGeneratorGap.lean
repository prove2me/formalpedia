-- Prove2me | Theorems.hex_3d.hex_2a.Thm_Noba2018_Periodic_Bridges_discountedGeneratorGap
-- name    : Noba2018.Periodic.Bridges.discountedGeneratorGap
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:46:18.410025+00:00
-- url     : https://prove2.me/theorems/3d2ad7a4-a149-5b9f-8329-a9c9f2543535
-- title:
--   Discounted generator comparison at the same first derivative
-- statement:
--   Compare the integrable jump increments, diffusion terms, and discount terms pointwise at the evaluation reserve.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.discountedGeneratorGap {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q x : ℝ) (hq : 0 ≤ q) (f g : ℝ → ℝ)
    (hf : L.GeneratorIntegrable f x) (hg : L.GeneratorIntegrable g x)
    (hD : deriv f x = deriv g x) (hDD : iteratedDeriv 2 f x ≤ iteratedDeriv 2 g x)
    (h0 : 0 ≤ f x-g x) (hgap : ∀ z ≤ x, f z-g z ≤ f x-g x) :
    L.generator f x-q*f x ≤ L.generator g x-q*g x := by sorry
