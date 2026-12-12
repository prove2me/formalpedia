-- Prove2me | solution 2 for NoncommutativeTraceGeometry.weyl_2x2_exact_square_trace_equality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:21:43.05077+00:00
-- url     : https://prove2.me/submissions/ba3add16-3a5c-4cb9-ac8e-ba34411ff217

import Mathlib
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
  intro detA detB a2_00 a2_01 a2_11 b2_00 b2_01 b2_11 trA2B2 ab00 ab01 ab10 ab11 detAB c01
  simp only [detA, detB, a2_00, a2_01, a2_11, b2_00, b2_01, b2_11, trA2B2, ab00, ab01, ab10, ab11, detAB, c01]
  refine ⟨by ring, by ring, by ring⟩
