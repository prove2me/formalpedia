-- Prove2me | solution 1 for crouzeixPolynomialScalarCompanion_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T12:39:20.941845+00:00
-- url     : https://prove2.me/submissions/e0708fb0-fb48-409f-ad1f-60fdb71e6cd3

import Definitions.hex_77.hex_fd.Def_Operator_Crouzeix_AuxOperator
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Definitions.hex_86.hex_e3.Def_Operator_Crouzeix_ScalarCompanion
import Theorems.hex_f4.hex_44.Thm_crouzeixPolynomialScalarCompanion_smul
import Theorems.hex_d4.hex_c5.Thm_mem_numericalRange
attribute [local simp] mem_numericalRange



set_option autoImplicit false
open Complex Filter MeasureTheory Set spectrum
open scoped Interval Real
theorem _root_.solution
    (Omega : SmoothJordanDomain) (z : ℂ) :
    crouzeixPolynomialScalarCompanion Omega 0 z = 0 := by
  simpa only [zero_smul, star_zero, zero_mul] using
    (crouzeixPolynomialScalarCompanion_smul Omega 0 (0 : Polynomial ℂ) z)
