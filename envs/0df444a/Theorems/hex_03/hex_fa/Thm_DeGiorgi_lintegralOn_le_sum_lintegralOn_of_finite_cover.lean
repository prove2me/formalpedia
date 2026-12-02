-- Prove2me | Theorems.hex_03.hex_fa.Thm_DeGiorgi_lintegralOn_le_sum_lintegralOn_of_finite_cover
-- name    : DeGiorgi.lintegralOn_le_sum_lintegralOn_of_finite_cover
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:29:29.623945+00:00
-- url     : https://prove2.me/theorems/03fa6ae5-5300-5153-815c-1f2c28b2d2cb
-- title:
--   De Giorgi: lintegral On le sum lintegral On of finite cover
-- statement:
--   The `lintegral` on a set is bounded by the sum of the `lintegral`s over any
--   finite cover of that set.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/FiniteCover.lean#L306-L317
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/FiniteCover.lean#L306-L317

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_22.hex_ce.Def_DeGiorgi_FiniteCover
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open DeGiorgi

theorem DeGiorgi.lintegralOn_le_sum_lintegralOn_of_finite_cover
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} {t : Finset ι}
    {s : Set α} {U : ι → Set α} {f : α → ℝ≥0∞}
    (hcover : s ⊆ ⋃ i ∈ t, U i) :
    (∫⁻ x in s, f x ∂ μ) ≤
      Finset.sum t (fun i => ∫⁻ x in U i, f x ∂ μ) := by sorry
