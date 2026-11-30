-- Prove2me | Theorems.hex_00.hex_b3.Thm_QEC_Coding_TannerLiftedProduct_jacobiLambertTerm_zero
-- name    : QEC.Coding.TannerLiftedProduct.jacobiLambertTerm_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T09:37:13.925192+00:00
-- url     : https://prove2.me/theorems/00b3b087-0294-415e-bea6-fa270112ee35
-- title:
--   Tanner Lifted Product: jacobi Lambert Term zero
-- statement:
--   The Tanner Lifted Product construction uses the jacobi Lambert Term zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/JacobiFourSquareIdentity.lean#L389-L391
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/JacobiFourSquareIdentity.lean#L389-L391

import Definitions.hex_86.hex_ca.Def_QEC_Coding_ExpanderCodes_JacobiTriangularProduct
import Definitions.hex_fa.hex_7e.Def_QEC_Coding_ExpanderCodes_JacobiLambertSeries
import Definitions.hex_ed.hex_74.Def_QEC_Coding_ExpanderCodes_JacobiTripleProductSpecialization
import Definitions.hex_ec.hex_51.Def_QEC_Coding_ExpanderCodes_JacobiFourSquareIdentity
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Filter PowerSeries
open scoped PowerSeries.WithPiTopology Topology

theorem QEC.Coding.TannerLiftedProduct.jacobiLambertTerm_zero : jacobiLambertTerm 0 = 0 := by sorry
