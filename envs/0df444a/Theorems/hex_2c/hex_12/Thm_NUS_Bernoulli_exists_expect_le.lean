-- Prove2me | Theorems.hex_2c.hex_12.Thm_NUS_Bernoulli_exists_expect_le
-- name    : NUS.Bernoulli.exists_expect_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:40:14.731607+00:00
-- url     : https://prove2.me/theorems/2c121461-57d6-5f7b-a59e-af7ce1e40f58
-- title:
--   Bernoulli: exists expect le
-- statement:
--   Averaging: some outcome is at least the mean.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L250-L259
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L250-L259

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.exists_expect_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (F : (ι → Bool) → ℝ) :
    ∃ ω : ι → Bool, expect θ F ≤ F ω := by sorry
