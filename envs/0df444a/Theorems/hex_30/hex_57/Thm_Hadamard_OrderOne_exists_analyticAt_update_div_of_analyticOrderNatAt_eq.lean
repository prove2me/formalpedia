-- Prove2me | Theorems.hex_30.hex_57.Thm_Hadamard_OrderOne_exists_analyticAt_update_div_of_analyticOrderNatAt_eq
-- name    : Hadamard.OrderOne.exists_analyticAt_update_div_of_analyticOrderNatAt_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:25:24.384661+00:00
-- url     : https://prove2.me/theorems/3057e7ba-269f-43be-8925-3dcfbe4f4edf
-- title:
--   Order One: exists analytic At update div of analytic Order Nat At eq
-- statement:
--   The Order One construction uses the exists analytic At update div of analytic Order Nat At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/QuotientCancellation.lean#L26-L61
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/QuotientCancellation.lean#L26-L61

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation
set_option autoImplicit false
open Complex Filter Topology
open scoped Topology
open Hadamard
open Hadamard.OrderOne

theorem Hadamard.OrderOne.exists_analyticAt_update_div_of_analyticOrderNatAt_eq
    {f g : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (hf' : analyticOrderAt f a ≠ ⊤) (hg' : analyticOrderAt g a ≠ ⊤)
    (hord : analyticOrderNatAt f a = analyticOrderNatAt g a) :
    ∃ q : ℂ, AnalyticAt ℂ (fun z => if z = a then q else f z / g z) a := by sorry
