-- Prove2me | Theorems.hex_40.hex_fd.Thm_LiCriterion_iteratedDeriv_conj_eq_of_conj_invariant
-- name    : LiCriterion.iteratedDeriv_conj_eq_of_conj_invariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:39:47.29252+00:00
-- url     : https://prove2.me/theorems/40fd0a63-2eba-472b-b2f4-e27059f76ec8
-- title:
--   Li Criterion: iterated Deriv conj eq of conj invariant
-- statement:
--   If `f` commutes with conjugation, then so do all iterated derivatives.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Pringsheim.lean#L71-L86
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Pringsheim.lean#L71-L86

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Definitions.hex_a4.hex_43.Def_Lc_LiCriterion_Pringsheim
set_option autoImplicit false
open Complex
open scoped ComplexConjugate
open LiCriterion

theorem LiCriterion.iteratedDeriv_conj_eq_of_conj_invariant (f : ℂ → ℂ) (hf : ∀ z, f (conj z) = conj (f z)) :
    ∀ n : ℕ, ∀ z : ℂ, (deriv^[n] f) (conj z) = conj ((deriv^[n] f) z) := by sorry
