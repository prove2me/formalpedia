-- Prove2me | solution 2 for PI.UnitaryCorollaryDerivatives.star_estimate_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:02:49.8115+00:00
-- url     : https://prove2.me/submissions/d7b12ba7-9942-4738-8a18-51c4dcd59069

import Definitions.hex_1b.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_CoreStarOf
import Definitions.hex_6b.hex_67.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_PolynomialBound
import Definitions.hex_f1.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_DjPoly
import Definitions.hex_0a.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_DjCurve
import Definitions.hex_2b.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_StarEstimateUnitary
import Theorems.hex_30.hex_5a.Thm_PI_UnitaryCorollaryDerivatives_coreStar_of
import Theorems.hex_4b.hex_bd.Thm_PI_UnitaryCorollaryDerivatives_determinant_curve_derivative
import Theorems.hex_94.hex_5d.Thm_PI_UnitaryCorollaryDerivatives_determinant_derivative_polynomial
import Theorems.hex_95.hex_65.Thm_PI_UnitaryCorollaryDerivatives_polynomial_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open PI PI.UnitaryCorollaryDerivatives
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PI.UnitaryCorollaryDerivatives
theorem _root_.solution : CoreStar :=
  coreStar_of polynomial_bound determinant_derivative_polynomial determinant_curve_derivative
end PI.UnitaryCorollaryDerivatives
