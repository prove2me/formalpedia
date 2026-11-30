-- Prove2me | Theorems.hex_0d.hex_9d.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_quadraticArtinSchreier_aeval_derivative_minpoly
-- name    : QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.quadraticArtinSchreier_aeval_derivative_minpoly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T14:49:24.013849+00:00
-- url     : https://prove2.me/theorems/0d9d030e-19ad-4698-b7ea-a985703331dc
-- title:
--   F256 Garcia Stichtenoth: quadratic Artin Schreier aeval derivative minpoly
-- statement:
--   The F256 Garcia Stichtenoth construction uses the quadratic Artin Schreier aeval derivative minpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Towers/QuadraticStepDifferent.lean#L619-L642
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Towers/QuadraticStepDifferent.lean#L619-L642

import Definitions.hex_d6.hex_37.Def_QEC_Coding_AlgebraicGeometry_Towers_QuadraticStep
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Definitions.hex_f9.hex_17.Def_QEC_Coding_AlgebraicGeometry_Towers_QuadraticStepDifferent
set_option autoImplicit false
open Polynomial
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
variable {K : Type*} [Field K] [Algebra F256 K]

theorem QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.quadraticArtinSchreier_aeval_derivative_minpoly
    (P : GlobalPlace F256 K) (a : K) (ha : P.order a = -1) :
    Polynomial.aeval (quadraticArtinSchreierIntegralRoot P a ha)
        (derivative (minpoly P.valuationRing
          (quadraticArtinSchreierIntegralRoot P a ha))) =
      quadraticArtinSchreierIntegralUniformizer P a ha := by sorry
