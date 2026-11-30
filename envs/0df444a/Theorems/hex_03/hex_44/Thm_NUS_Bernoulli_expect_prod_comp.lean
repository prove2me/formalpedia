-- Prove2me | Theorems.hex_03.hex_44.Thm_NUS_Bernoulli_expect_prod_comp
-- name    : NUS.Bernoulli.expect_prod_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:41:14.997172+00:00
-- url     : https://prove2.me/theorems/0344b1b6-1999-44c0-a450-5bcb2d6acec5
-- title:
--   Bernoulli: expect prod comp
-- statement:
--   Expectation of a product of per-coordinate functions factorizes.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L291-L302
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L291-L302

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.expect_prod_comp (θ : ℝ) (g : ι → Bool → ℝ) :
    expect θ (fun ω => ∏ t, g t (ω t)) = ∏ t, (θ * g t true + (1 - θ) * g t false) := by sorry
