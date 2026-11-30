-- Prove2me | Theorems.hex_45.hex_f0.Thm_Scott1980_Neighborhood_testBit_xor_and_self
-- name    : Scott1980.Neighborhood.testBit_xor_and_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:25.317176+00:00
-- url     : https://prove2.me/theorems/45f0ef8d-b1dd-58b3-8b1f-fe3a382308f3
-- title:
--   Neighborhood: test Bit xor and self
-- statement:
--   **The bitwise "and-not" identity**: `a ^^^ (a &&& b) = a` on bits where `b`'s bit is `0`, and
--   `= 0` on bits where `b`'s bit is `1` (whether or not `a`'s bit is set) — i.e. exactly "`a`'s bits
--   with `b`'s bits cleared". Mirrors `levelSet_inter`'s own `&&&`-formula; here `^^^` combines with
--   `&&&` instead, since `a &&& b` is always a "submask" of `a` (every set bit of `a &&& b` is already a
--   set bit of `a`), so XOR-ing it out just clears exactly those shared bits.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L100-L103
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L100-L103

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.testBit_xor_and_self (a b : ℕ) (i : ℕ) :
    (a ^^^ (a &&& b)).testBit i = (a.testBit i && !b.testBit i) := by sorry
