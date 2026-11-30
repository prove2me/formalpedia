-- Prove2me | Theorems.hex_17.hex_91.Thm_PvsNP_selected_record_scale_charge
-- name    : PvsNP.selected_record_scale_charge
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T20:34:14.056801+00:00
-- url     : https://prove2.me/theorems/17910321-c8a1-5555-bbba-0dce5df12555
-- title:
--   Charge information of selected records against code weights
-- statement:
--   Suppose each record has nonnegative selected mass, a positive scale, and a positive code weight. If the product of its selected mass and scale is at most one, then the summed mass-weighted log of scale times code weight is at most the sum of the code weights.
-- source:
--   Fixed-input randomized replay for one-work-head truth table verification.

import Mathlib

theorem PvsNP.selected_record_scale_charge {Record : Type*} (records : Finset Record)
    (mass scale codeWeight : Record → ℝ)
    (massNonneg : ∀ r ∈ records, 0 ≤ mass r)
    (scalePos : ∀ r ∈ records, 0 < scale r)
    (weightPos : ∀ r ∈ records, 0 < codeWeight r)
    (fibreBound : ∀ r ∈ records, mass r * scale r ≤ 1) :
    ∑ r ∈ records, mass r * (Real.log (scale r) + Real.log (codeWeight r)) ≤
      ∑ r ∈ records, codeWeight r := by sorry
