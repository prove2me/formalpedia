-- Prove2me | Theorems.hex_39.hex_0c.Thm_XiZeros_mul_eq_zero_of_ne_zero_left
-- name    : XiZeros.mul_eq_zero_of_ne_zero_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:33:03.560278+00:00
-- url     : https://prove2.me/theorems/390c83fa-bf9a-4c71-b9f3-d8a0a538d04e
-- title:
--   Xi Zeros: mul eq zero of ne zero left
-- statement:
--   If a product is zero and the first factor is nonzero, then the second factor is zero.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/XiZeros.lean#L119-L122
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/XiZeros.lean#L119-L122

import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros
set_option autoImplicit false
open Complex
open scoped BigOperators
open XiZeros

theorem XiZeros.mul_eq_zero_of_ne_zero_left {a b : ℂ} (ha : a ≠ 0) (hab : a * b = 0) : b = 0 := by sorry
