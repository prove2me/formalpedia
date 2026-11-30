-- Prove2me | Theorems.hex_09.hex_28.Thm_Nikodym_Scaffold_trace_nsmul
-- name    : Nikodym.Scaffold.trace_nsmul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:09.451229+00:00
-- url     : https://prove2.me/theorems/09283dff-d811-4ddc-af55-671f69612546
-- title:
--   Scaffold: trace nsmul
-- statement:
--   Blueprint S02: the trace respects `ℕ`-scalars.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L195-L196
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L195-L196

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι]
variable (σ : ι → R →+* ℝ)

theorem Nikodym.Scaffold.trace_nsmul (n : ℕ) (x : R) : trace σ (n • x) = n * trace σ x := by sorry
