-- Prove2me | solution 1 for DualChowExtensions.non_diamond_rigidity_n57_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:17:54.09217+00:00
-- url     : https://prove2.me/submissions/a02fb5f8-0df9-4946-bf2e-b303113a7a96

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution :
    let n : Nat := 57
    let a1 : Int := n
    let a2 : Int := (n * (n - 1)) / 2
    let a12 : Int := 2 * a2
    let c3 : Int := (n * (n - 1) * (n - 2)) / 6
    let a3_1   : Int := c3 - 11 * (4 - 1) - (10 - 1) - (56 - 1)
    let a13_1  : Int := 3 * c3 - 11 * (12 - 4) - (30 - 5) - (168 - 8)
    let a23_1  : Int := 3 * c3 - 11 * (12 - 6) - (30 - 10) - (168 - 28)
    let a123_1 : Int := 6 * c3 - 11 * (24 - 12) - (60 - 20) - (336 - 56)
    let a3_2   : Int := c3 - 5 * (20 - 1)
    let a13_2  : Int := 3 * c3 - 5 * (60 - 6)
    let a23_2  : Int := 3 * c3 - 5 * (60 - 15)
    let a123_2 : Int := 6 * c3 - 5 * (120 - 30)
    let b2     := a2 - 1
    let b3_1   := a3_1 - 1
    let b3_2   := a3_2 - 1
    let b13_1  := a13_1 - a1 - a3_1 + 1
    let b13_2  := a13_2 - a1 - a3_2 + 1
    let b23_1  := a23_1 - a2 - a3_1 + 1
    let b23_2  := a23_2 - a2 - a3_2 + 1
    let b123_1 := a123_1 - a12 - a13_1 - a23_1 + a1 + a2 + a3_1 - 1
    let b123_2 := a123_2 - a12 - a13_2 - a23_2 + a1 + a2 + a3_2 - 1
    11 * 4 + 5 + 8 = 57
    ∧ 5 * 6 ≤ 57
    ∧ b123_1 = 27670 ∧ b123_2 = 27670
    ∧ b13_1 + b23_1 = 115084 ∧ b13_2 + b23_2 = 115084
    ∧ a3_1 = 29163 ∧ a3_2 = 29165
    ∧ (b2 + b3_1 + b13_1 + b23_1) - (b2 + b3_2 + b13_2 + b23_2) = -2 := by
  decide
