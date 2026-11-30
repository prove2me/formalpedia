-- Prove2me | Theorems.hex_1b.hex_b3.Thm_LiCriterion_not_analyticAt_logDeriv_of_analyticAt_of_eq_zero
-- name    : LiCriterion.not_analyticAt_logDeriv_of_analyticAt_of_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:13:33.961688+00:00
-- url     : https://prove2.me/theorems/1bb34ddd-5c18-4dc6-821c-abef606fb9ab
-- title:
--   Li Criterion: not analytic At log Deriv of analytic At of eq zero
-- statement:
--   A nontrivial zero of an analytic function forces the logarithmic derivative
--   to be non-analytic.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/LogDerivPole.lean#L264-L270
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/LogDerivPole.lean#L264-L270

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.NhdsWithin
import Definitions.hex_db.hex_9e.Def_Lc_LiCriterion_LogDerivPole
set_option autoImplicit false
open scoped Topology
open Filter
open LiCriterion

theorem LiCriterion.not_analyticAt_logDeriv_of_analyticAt_of_eq_zero {f : ℂ → ℂ} {z0 : ℂ}
    (hf : AnalyticAt ℂ f z0) (hf0 : f z0 = 0) (hne : ¬ (∀ᶠ z in 𝓝 z0, f z = 0)) :
    ¬ AnalyticAt ℂ (_root_.logDeriv f) z0 := by sorry
