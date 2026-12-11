-- Prove2me | solution 1 for DualChowExtensions.rank4_hermitian3_interlacing_all_q
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:15:16.532583+00:00
-- url     : https://prove2.me/submissions/36e52dd2-eb0c-49cf-b43a-a1e10f69887a

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP
import Theorems.hex_80.hex_d4.Thm_DualChowExtensions_evalP_add
import Theorems.hex_18.hex_26.Thm_DualChowExtensions_evalP_mul
import Theorems.hex_78.hex_9d.Thm_DualChowExtensions_evalP_pos_of_isPosShift
import Theorems.hex_50.hex_9c.Thm_DualChowExtensions_evalP_sub

open DualChowExtensions

theorem solution (q : Int) (hq : 2 ≤ q) :
    let b2   := evalP q [0, 1, 0, 1, 2, -1, 2, -1, 1]
    let b12  := evalP q [0, 0, 0, 0, 0, 1, 0, 2, -1, 1]
    let b13  := evalP q [0, 0, 0, 0, 1, 1, 0, 2, 0, 1]
    let b23  := evalP q [0, 0, 0, 1, -1, 1, 1, -1, 2, -1, 1]
    let b123 := evalP q [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1]
    b123 * b2 < b23 * b12
    ∧ b123 * b2 < (b23 + b13) * b12
    ∧ (3 ≤ q → b13 * b12 < b123 * b2) := by
  intro b2 b12 b13 b23 b123
  let p_b2   : List Int := [0, 1, 0, 1, 2, -1, 2, -1, 1]
  let p_b12  : List Int := [0, 0, 0, 0, 0, 1, 0, 2, -1, 1]
  let p_b13  : List Int := [0, 0, 0, 0, 1, 1, 0, 2, 0, 1]
  let p_b23  : List Int := [0, 0, 0, 1, -1, 1, 1, -1, 2, -1, 1]
  let p_b123 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1]
  let d23    := polySub (polyMul p_b23 p_b12) (polyMul p_b123 p_b2)
  let dfull  := polySub (polyMul (polyAdd p_b23 p_b13) p_b12) (polyMul p_b123 p_b2)
  let dfail  := polySub (polyMul p_b123 p_b2) (polyMul p_b13 p_b12)
  have h1 : 0 < evalP q d23 := evalP_pos_of_isPosShift 2 q hq d23 (by decide)
  have h2 : 0 < evalP q dfull := evalP_pos_of_isPosShift 2 q hq dfull (by decide)
  have h3 : 3 ≤ q → 0 < evalP q dfail := fun hq3 => evalP_pos_of_isPosShift 3 q hq3 dfail (by decide)
  have e1 : evalP q d23 = b23 * b12 - b123 * b2 := by
    dsimp only [d23, b2, b12, b23, b123, p_b2, p_b12, p_b23, p_b123]
    rw [evalP_sub, evalP_mul, evalP_mul]
  have e2 : evalP q dfull = (b23 + b13) * b12 - b123 * b2 := by
    dsimp only [dfull, b2, b12, b13, b23, b123, p_b2, p_b12, p_b13, p_b23, p_b123]
    rw [evalP_sub, evalP_mul, evalP_add, evalP_mul]
  have e3 : evalP q dfail = b123 * b2 - b13 * b12 := by
    dsimp only [dfail, b2, b12, b13, b123, p_b2, p_b12, p_b13, p_b123]
    rw [evalP_sub, evalP_mul, evalP_mul]
  refine ⟨by omega, by omega, fun hq3 => by have := h3 hq3; omega⟩
