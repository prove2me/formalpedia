-- Prove2me | Theorems.hex_28.hex_e5.Thm_SmoothJordanDomain_canonicalOrientation_hasMergelyanPolynomialApproximation_iff
-- name    : SmoothJordanDomain.canonicalOrientation_hasMergelyanPolynomialApproximation_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:51:18.496291+00:00
-- url     : https://prove2.me/theorems/28e5f04f-1729-4f6a-9217-9d7dfbe2835e
-- title:
--   Smooth Jordan Domain: canonical Orientation has Mergelyan Polynomial Approximation iff
-- statement:
--   The Smooth Jordan Domain construction uses the canonical Orientation has Mergelyan Polynomial Approximation iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/Crouzeix/SmoothJordanExhaustion.lean#L236-L241
-- source:
--   https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/Crouzeix/SmoothJordanExhaustion.lean#L236-L241

import Definitions.hex_ff.hex_7b.Def_Operator_Crouzeix_ResolventContourHomotopy
import Definitions.hex_37.hex_35.Def_Operator_Crouzeix_PalenciaSmoothApproximation
import Definitions.hex_b2.hex_d1.Def_Operator_Crouzeix_PolynomialCauchyFromResolventMass
import Definitions.hex_8e.hex_87.Def_Operator_Crouzeix_ResolventCauchyKernel
import Definitions.hex_67.hex_56.Def_Operator_Crouzeix_ScalarCompanionBoundaryMeasureMass
import Definitions.hex_68.hex_3f.Def_Operator_Crouzeix_ScalarCompanionRadialAssembly
import Definitions.hex_13.hex_25.Def_Operator_Crouzeix_SmoothJordanExhaustion
set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped InnerProductSpace Interval Real

theorem SmoothJordanDomain.canonicalOrientation_hasMergelyanPolynomialApproximation_iff
    (Omega : SmoothJordanDomain) :
    Omega.canonicalOrientation.HasMergelyanPolynomialApproximation ↔
      Omega.HasMergelyanPolynomialApproximation := by sorry
