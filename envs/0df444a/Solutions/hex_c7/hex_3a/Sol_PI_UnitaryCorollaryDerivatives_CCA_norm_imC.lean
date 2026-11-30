-- Prove2me | solution 1 for PI.UnitaryCorollaryDerivatives.CCA.norm_imC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:28:03.294905+00:00
-- url     : https://prove2.me/submissions/9215e41f-0525-4b8f-bc72-fe6dc5bc044f

import Definitions.hex_e6.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_CoreStar
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_2b.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_CompCA
import Theorems.hex_92.hex_ac.Thm_PI_UnitaryCorollaryDerivatives_CCA_imC_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate ContDiff
noncomputable section
open PI PI.UnitaryCorollaryDerivatives PI.UnitaryCorollaryDerivatives.CCA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace PI.UnitaryCorollaryDerivatives.CCA
theorem _root_.solution (z : ℂ) : ‖imC z‖ ≤ ‖z‖ := by
  rw [imC_apply, Complex.norm_real, Real.norm_eq_abs]
  first
  | exact Complex.abs_im_le_norm z
  | exact Complex.abs_im_le_abs z
end PI.UnitaryCorollaryDerivatives.CCA
