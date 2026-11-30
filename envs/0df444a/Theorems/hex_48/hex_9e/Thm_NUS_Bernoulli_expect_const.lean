-- Prove2me | Theorems.hex_48.hex_9e.Thm_NUS_Bernoulli_expect_const
-- name    : NUS.Bernoulli.expect_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:49:06.154777+00:00
-- url     : https://prove2.me/theorems/489e9880-987b-5397-8545-4d7350b6dcd9
-- title:
--   Bernoulli: expect const
-- statement:
--   The expectation of a constant.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L219-L221
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L219-L221

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.expect_const (θ c : ℝ) : expect θ (fun _ : ι → Bool => c) = c := by sorry
