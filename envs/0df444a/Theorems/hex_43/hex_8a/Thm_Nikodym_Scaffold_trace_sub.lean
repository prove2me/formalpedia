-- Prove2me | Theorems.hex_43.hex_8a.Thm_Nikodym_Scaffold_trace_sub
-- name    : Nikodym.Scaffold.trace_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:51:09.216649+00:00
-- url     : https://prove2.me/theorems/438a6050-3111-58b2-8354-df13e5458175
-- title:
--   Scaffold: trace sub
-- statement:
--   Blueprint S02: the trace respects subtraction.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L180-L181
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L180-L181

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι]
variable (σ : ι → R →+* ℝ)

theorem Nikodym.Scaffold.trace_sub (x y : R) : trace σ (x - y) = trace σ x - trace σ y := by sorry
