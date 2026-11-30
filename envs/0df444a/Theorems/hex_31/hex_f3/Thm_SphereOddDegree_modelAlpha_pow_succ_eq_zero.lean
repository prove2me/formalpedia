-- Prove2me | Theorems.hex_31.hex_f3.Thm_SphereOddDegree_modelAlpha_pow_succ_eq_zero
-- name    : SphereOddDegree.modelAlpha_pow_succ_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:03:03.169397+00:00
-- url     : https://prove2.me/theorems/31f3feec-4ab9-4068-b52c-9e8daeeabcd8
-- title:
--   Sphere Odd Degree: model Alpha pow succ eq zero
-- statement:
--   **The truncation relation.** `αⁿ⁺¹ = 0` in the model ring — this is the
--   defining relation of `F₂[α]/(αⁿ⁺¹)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingModel.lean#L92-L94
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingModel.lean#L92-L94

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.Finrank
import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
set_option autoImplicit true
open Polynomial
open SphereOddDegree

theorem SphereOddDegree.modelAlpha_pow_succ_eq_zero (n : ℕ) :
    (modelAlpha n) ^ (n + 1) = 0 := by sorry
