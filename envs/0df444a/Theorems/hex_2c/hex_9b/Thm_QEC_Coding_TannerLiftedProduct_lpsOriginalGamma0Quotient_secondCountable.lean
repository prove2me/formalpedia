-- Prove2me | Theorems.hex_2c.hex_9b.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalGamma0Quotient_secondCountable
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalGamma0Quotient_secondCountable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T22:38:31.532497+00:00
-- url     : https://prove2.me/theorems/2c9b13fb-127e-4419-b42b-59fa1660ebc3
-- title:
--   Tanner Lifted Product: lps Original Gamma0 Quotient second Countable
-- statement:
--   The ORIGINAL quotient is second countable as a genuine open quotient of the upper half-plane.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalCompactCore.lean#L165-L168
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalCompactCore.lean#L165-L168

import Definitions.hex_e9.hex_db.Def_QEC_Coding_ExpanderCodes_LPSOriginalCuspOrbits
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Definitions.hex_a2.hex_ce.Def_QEC_Coding_ExpanderCodes_LPSOriginalCompactCore
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Pointwise Modular
noncomputable section
open scoped Classical

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalGamma0Quotient_secondCountable (N : ℕ) :
    SecondCountableTopology (MulAction.orbitRel.Quotient
      (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ℍ) := by sorry
