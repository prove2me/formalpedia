-- Prove2me | Theorems.hex_10.hex_c2.Thm_LoeffenRenaud2010_Bridges_negative_jump_measure_sigma_finite
-- name    : LoeffenRenaud2010.Bridges.negative_jump_measure_sigma_finite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:27:19.688268+00:00
-- url     : https://prove2.me/theorems/10c2f876-210b-5e9e-bd99-7c5665f6e66b
-- title:
--   A negative jump measure with finite tails is sigma-finite
-- statement:
--   Cover the negative half-line with the tails bounded away from zero and add the null nonnegative half-line.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Tactic

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.negative_jump_measure_sigma_finite (ν : Measure ℝ) (hz : ν (Ici 0) = 0)
    (hfar : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ν (Iic (-δ)) < ⊤) :
    SigmaFinite ν := by
  sorry
