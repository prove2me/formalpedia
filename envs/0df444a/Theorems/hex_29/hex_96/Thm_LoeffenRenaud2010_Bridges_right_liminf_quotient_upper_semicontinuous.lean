-- Prove2me | Theorems.hex_29.hex_96.Thm_LoeffenRenaud2010_Bridges_right_liminf_quotient_upper_semicontinuous
-- name    : LoeffenRenaud2010.Bridges.right_liminf_quotient_upper_semicontinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:21:52.223799+00:00
-- url     : https://prove2.me/theorems/29965d19-7ad1-5317-8369-aef42ccc4591
-- title:
--   Upper semicontinuity of a quotient at a positive right liminf
-- statement:
--   At the endpoint the denominator is its right liminf. For a nonnegative limiting numerator, every positive trial denominator below that liminf yields an eventual upper bound. An actual extended denominator limit handles signed numerators.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Algebra.Order.Field

open Set Filter AvramDividend.Classical
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.right_liminf_quotient_upper_semicontinuous (N d : ℝ → ℝ)
    (hN : ContinuousWithinAt N (Ici 0) 0)
    (hD : 0 < liminf (fun x => (d x : EReal)) (𝓝[>] (0 : ℝ)))
    (hCase : 0 ≤ N 0 ∨
      Tendsto (fun x => (d x : EReal)) (𝓝[>] (0 : ℝ))
        (𝓝 (liminf (fun x => (d x : EReal)) (𝓝[>] (0 : ℝ))))) :
    UpperSemicontinuousWithinAt
      (fun x => divE (N x) (if x = 0 then
        liminf (fun y => (d y : EReal)) (𝓝[>] (0 : ℝ)) else (d x : EReal))) (Ici 0) 0 := by
  sorry
