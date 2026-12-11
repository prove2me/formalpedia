-- Prove2me | solution 1 for DualChowExtensions.non_diamond_rigidity_infinite_family_all_t
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:17:37.217119+00:00
-- url     : https://prove2.me/submissions/5448d995-0a10-448e-8f2c-d8fbdc07b328

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution (n t c3 a1 a2 a12 : Int)
    (ht : 1 ≤ t) (hn : 57 * t ≤ n) :
    let a3_1   : Int := c3 - (11 * t) * (4 - 1) - t * (10 - 1) - t * (56 - 1)
    let a13_1  : Int := 3 * c3 - (11 * t) * (12 - 4) - t * (30 - 5) - t * (168 - 8)
    let a23_1  : Int := 3 * c3 - (11 * t) * (12 - 6) - t * (30 - 10) - t * (168 - 28)
    let a123_1 : Int := 6 * c3 - (11 * t) * (24 - 12) - t * (60 - 20) - t * (336 - 56)
    let a3_2   : Int := c3 - (5 * t) * (20 - 1)
    let a13_2  : Int := 3 * c3 - (5 * t) * (60 - 6)
    let a23_2  : Int := 3 * c3 - (5 * t) * (60 - 15)
    let a123_2 : Int := 6 * c3 - (5 * t) * (120 - 30)
    let b2     := a2 - 1
    let b3_1   := a3_1 - 1
    let b3_2   := a3_2 - 1
    let b13_1  := a13_1 - a1 - a3_1 + 1
    let b13_2  := a13_2 - a1 - a3_2 + 1
    let b23_1  := a23_1 - a2 - a3_1 + 1
    let b23_2  := a23_2 - a2 - a3_2 + 1
    let b123_1 := a123_1 - a12 - a13_1 - a23_1 + a1 + a2 + a3_1 - 1
    let b123_2 := a123_2 - a12 - a13_2 - a23_2 + a1 + a2 + a3_2 - 1
    (11 * t) * 4 + t * 5 + t * 8 ≤ n
    ∧ (5 * t) * 6 ≤ n
    ∧ b123_1 = b123_2
    ∧ b13_1 + b23_1 = b13_2 + b23_2
    ∧ (b2 + b3_1 + b13_1 + b23_1) - (b2 + b3_2 + b13_2 + b23_2) = -2 * t := by
  intro a3_1 a13_1 a23_1 a123_1 a3_2 a13_2 a23_2 a123_2 b2 b3_1 b3_2 b13_1 b13_2 b23_1 b23_2 b123_1 b123_2
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩
