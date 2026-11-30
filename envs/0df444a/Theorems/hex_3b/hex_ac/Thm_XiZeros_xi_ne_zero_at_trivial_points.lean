-- Prove2me | Theorems.hex_3b.hex_ac.Thm_XiZeros_xi_ne_zero_at_trivial_points
-- name    : XiZeros.xi_ne_zero_at_trivial_points
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:33:00.350229+00:00
-- url     : https://prove2.me/theorems/3bac69ed-73cf-4acb-bf97-53e0068ef63a
-- title:
--   Xi Zeros: xi ne zero at trivial points
-- statement:
--   ξ has no zeros at s=0 or s=1
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/XiZeros.lean#L75-L83
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/XiZeros.lean#L75-L83

import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros
set_option autoImplicit false
open Complex
open scoped BigOperators
open XiZeros

theorem XiZeros.xi_ne_zero_at_trivial_points :
    riemannXi 0 ≠ 0 ∧ riemannXi 1 ≠ 0 := by sorry
