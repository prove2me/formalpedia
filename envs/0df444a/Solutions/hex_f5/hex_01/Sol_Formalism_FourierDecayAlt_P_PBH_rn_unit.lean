-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.rn_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:56:15.006101+00:00
-- url     : https://prove2.me/submissions/40febe92-4186-488e-afc7-fd443336ba46

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Theorems.hex_d2.hex_0f.Thm_Formalism_FourierDecayAlt_P_Ux3_rn_inv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
open Dx2.Split
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution {n ρ' : ℕ} (x : U.RC k n ρ') : IsUnit (U.Rn k n ρ' x).det :=
  Matrix.isUnit_det_of_left_inverse (Ux3.rn_inv_mul x)
end Formalism.FourierDecayAlt.P.PBH
