-- Prove2me | Theorems.hex_35.hex_3c.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalClearedAffineCusp_analytic
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalClearedAffineCusp_analytic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T00:09:19.559189+00:00
-- url     : https://prove2.me/theorems/353c42eb-e245-49f0-9ee8-c1bbde0dce99
-- title:
--   Tanner Lifted Product: lps Original Cleared Affine Cusp analytic
-- statement:
--   The actual cleared affine cusp function is analytic at zero.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalIntegerModularEquation.lean#L459-L465
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalIntegerModularEquation.lean#L459-L465

import Definitions.hex_24.hex_e1.Def_QEC_Coding_ExpanderCodes_LPSOriginalExactFunctionFieldDegree
import Definitions.hex_2c.hex_0a.Def_QEC_Coding_ExpanderCodes_LPSOriginalExactStabilizer
import Definitions.hex_48.hex_a7.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerQExpansion
import Definitions.hex_5a.hex_4b.Def_QEC_Coding_ExpanderCodes_LPSOriginalRationalModularEquation
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Definitions.hex_00.hex_59.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerModularEquation
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped UpperHalfPlane MatrixGroups
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalClearedAffineCusp_analytic (B m : ℕ) (hm : m≠0) (r : ℚ) :
    AnalyticAt ℂ (lpsOriginalClearedAffineCusp B m r) 0 := by sorry
