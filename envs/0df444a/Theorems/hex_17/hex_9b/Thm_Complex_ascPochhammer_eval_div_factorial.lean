-- Prove2me | Theorems.hex_17.hex_9b.Thm_Complex_ascPochhammer_eval_div_factorial
-- name    : Complex.ascPochhammer_eval_div_factorial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:32.279575+00:00
-- url     : https://prove2.me/theorems/179b0abf-fbba-41f5-b7fa-ef70223ec103
-- title:
--   Complex: asc Pochhammer eval div factorial
-- statement:
--   Ascending Pochhammer symbols divided by factorials are the binomial-ring multichoose
--   coefficients.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BinomialSeries.lean#L28-L35
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BinomialSeries.lean#L28-L35

module
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
set_option autoImplicit true
@[expose] public section
open scoped Topology
public section
noncomputable section
open Complex

theorem Complex.ascPochhammer_eval_div_factorial (a : ℂ) (n : ℕ) :
    (ascPochhammer ℂ n).eval a / (n.factorial : ℂ) = Ring.multichoose a n := by sorry
