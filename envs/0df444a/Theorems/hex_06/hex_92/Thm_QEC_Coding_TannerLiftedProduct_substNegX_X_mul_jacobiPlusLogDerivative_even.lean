-- Prove2me | Theorems.hex_06.hex_92.Thm_QEC_Coding_TannerLiftedProduct_substNegX_X_mul_jacobiPlusLogDerivative_even
-- name    : QEC.Coding.TannerLiftedProduct.substNegX_X_mul_jacobiPlusLogDerivative_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T09:37:28.621599+00:00
-- url     : https://prove2.me/theorems/0692a35c-cce8-42cc-8b8a-a41c8c6d60c3
-- title:
--   Tanner Lifted Product: subst Neg X X mul jacobi Plus Log Derivative even
-- statement:
--   The Tanner Lifted Product construction uses the subst Neg X X mul jacobi Plus Log Derivative even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/JacobiFourSquareIdentity.lean#L303-L318
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/JacobiFourSquareIdentity.lean#L303-L318

import Definitions.hex_86.hex_ca.Def_QEC_Coding_ExpanderCodes_JacobiTriangularProduct
import Definitions.hex_fa.hex_7e.Def_QEC_Coding_ExpanderCodes_JacobiLambertSeries
import Definitions.hex_ed.hex_74.Def_QEC_Coding_ExpanderCodes_JacobiTripleProductSpecialization
import Definitions.hex_ec.hex_51.Def_QEC_Coding_ExpanderCodes_JacobiFourSquareIdentity
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Filter PowerSeries
open scoped PowerSeries.WithPiTopology Topology

theorem QEC.Coding.TannerLiftedProduct.substNegX_X_mul_jacobiPlusLogDerivative_even (n : ℕ) :
    substNegX
        (PowerSeries.X * jacobiPlusLogDerivative (2 * (n + 1))) =
      jacobiLambertTerm (2 * (n + 1)) -
        jacobiLambertTerm (4 * (n + 1)) := by sorry
