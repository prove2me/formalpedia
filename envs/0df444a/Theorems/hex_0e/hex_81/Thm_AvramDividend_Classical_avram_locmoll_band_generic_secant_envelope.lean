-- Prove2me | Theorems.hex_0e.hex_81.Thm_AvramDividend_Classical_avram_locmoll_band_generic_secant_envelope
-- name    : AvramDividend.Classical.avram_locmoll_band_generic_secant_envelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:36:13.436872+00:00
-- url     : https://prove2.me/theorems/0e8104b7-1367-5c62-a5ac-59f05acd4bc9
-- title:
--   Measurable ordered secant step functions on a compact range have an integrable uniform envelope
-- statement:
--   Measurable ordered secant step functions on a compact range have an integrable uniform envelope
-- source:
--   Physical cell envelope and ledger, 477d5922 and b1fb1ecb

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_generic_secant_envelope
    (μ : Measure ℝ) [IsFiniteMeasure μ] (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (a b c : ℕ → ℝ → ℝ) (E : ℝ → ℝ) (L : ℝ)
    (hmeas : ∀ n, Measurable (a n) ∧ Measurable (b n) ∧ Measurable (c n))
    (hE : Measurable E)
    (hdom : ∀ n, ∀ᵐ t ∂μ, a n t ∈ Icc (-L) L ∧ b n t ∈ Icc (-L) L ∧
      b n t ≤ a n t ∧ |c n t| ≤ 1 ∧ |E t| ≤ 1) :
    let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
    let F : ℕ → ℝ → ℝ := fun n t => E t - c n t * Q (a n t) (b n t)
    ∃ K : ℝ, (∀ n, AEStronglyMeasurable (F n) μ) ∧
      Integrable (fun _ : ℝ => K) μ ∧ (∀ n, ∀ᵐ t ∂μ, ‖F n t‖ ≤ K) := by sorry
