-- Prove2me | Theorems.hex_3d.hex_38.Thm_Noba2018_Periodic_Bridges_discountedGeneratorTranslation
-- name    : Noba2018.Periodic.Bridges.discountedGeneratorTranslation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:40:40.347822+00:00
-- url     : https://prove2.me/theorems/3d384a38-5f26-513c-8d97-83e511fff195
-- title:
--   Translate the actual discounted generator and its jump domain
-- statement:
--   Translate the derivatives and identify the translated jump integrand pointwise.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.discountedGeneratorTranslation {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ)
    (q a x : ℝ) :
    let F (u : ℝ) := f (u-a)
    (L.GeneratorIntegrable F (x+a) ↔ L.GeneratorIntegrable f x) ∧
      discountedGenerator L q F (x+a) = discountedGenerator L q f x := by sorry
