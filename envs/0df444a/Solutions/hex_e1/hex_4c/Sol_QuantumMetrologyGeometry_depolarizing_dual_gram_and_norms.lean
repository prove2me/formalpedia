-- Prove2me | solution 1 for QuantumMetrologyGeometry.depolarizing_dual_gram_and_norms
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:29:58.224807+00:00
-- url     : https://prove2.me/submissions/24819d78-ec81-4dc8-8bc3-07cc701881f5

import Mathlib
import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (k l s b nk nl : Int) :
    let d := k + l
    let A := b - s + d * k * s
    let B := b - s + d * l * s
    (d * d * s + (b - s)) * k + (b - s) * l = d * A ∧
    (d * d * s + (b - s)) * l + (b - s) * k = d * B ∧
    2 * s * nk - s * (nk + nl) = s * (nk + nl) - 2 * s * nl := by
  intro d A B
  refine ⟨by simp only [d, A]; ring, by simp only [d, B]; ring, by ring⟩
