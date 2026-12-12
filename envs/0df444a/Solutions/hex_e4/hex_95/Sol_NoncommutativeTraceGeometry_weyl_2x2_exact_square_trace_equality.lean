-- Prove2me | solution 1 for NoncommutativeTraceGeometry.weyl_2x2_exact_square_trace_equality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:20:52.28565+00:00
-- url     : https://prove2.me/submissions/f0c9844c-ce31-46a1-bbe0-9a228c872075

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem solution (a0 a1 a2 b0 b1 b2 : Int) :
    let detA := a0 * a2 - a1 ^ 2
    let detB := b0 * b2 - b1 ^ 2
    let a2_00 := a0 ^ 2 + a1 ^ 2
    let a2_01 := a1 * (a0 + a2)
    let a2_11 := a1 ^ 2 + a2 ^ 2
    let b2_00 := b0 ^ 2 + b1 ^ 2
    let b2_01 := b1 * (b0 + b2)
    let b2_11 := b1 ^ 2 + b2 ^ 2
    let trA2B2 := a2_00 * b2_00 + 2 * a2_01 * b2_01 + a2_11 * b2_11
    let ab00 := a0 * b0 + a1 * b1
    let ab01 := a0 * b1 + a1 * b2
    let ab10 := a1 * b0 + a2 * b1
    let ab11 := a1 * b1 + a2 * b2
    let detAB := ab00 * ab11 - ab01 * ab10
    let c01 := ab01 - ab10
    detAB = detA * detB ∧
    (ab00 + ab11) ^ 2 = (ab00 ^ 2 + 2 * ab01 * ab10 + ab11 ^ 2) + 2 * detAB ∧
    2 * ((trA2B2 + 2 * detA * detB) - (ab00 + ab11) ^ 2) = 2 * c01 ^ 2 := by
  exact ⟨by grind, by grind, by grind⟩
