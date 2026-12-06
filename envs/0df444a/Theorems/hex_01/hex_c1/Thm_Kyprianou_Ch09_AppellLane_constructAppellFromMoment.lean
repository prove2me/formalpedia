-- Prove2me | Theorems.hex_01.hex_c1.Thm_Kyprianou_Ch09_AppellLane_constructAppellFromMoment
-- name    : Kyprianou.Ch09.AppellLane.constructAppellFromMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T05:24:20.734959+00:00
-- url     : https://prove2.me/theorems/01c1633b-9be8-566a-ba7a-71cdc8e2cf63
-- title:
--   Construct a finite Appell family from moments
-- statement:
--   Induct on the degree, integrating the previous polynomial and choosing the constant to centre its expectation.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues

set_option autoImplicit false
open MeasureTheory Filter Polynomial
open scoped BigOperators

theorem Kyprianou.Ch09.AppellLane.constructAppellFromMoment {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hy : AEMeasurable Y P) (hpos : ∀ᵐ w ∂P, 0 ≤ Y w)
    (hMoment : Integrable (fun w => Y w ^ n) P) :
    ∃ Q : ℕ → Polynomial ℝ, Kyprianou.Ch09.B1.AppellPolynomialFamily P Y n Q := by sorry
