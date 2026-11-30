-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.eval_xPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:39:50.476675+00:00
-- url     : https://prove2.me/submissions/a0e07fdd-61c0-4832-b5d1-0d8cbc8fe3ec

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution (P : M.Par) (ρ : M.Ty P) (Y : ℂ) : (xPoly P ρ).eval Y = M.xC P ρ Y := by
  simp [xPoly, M.xC, Polynomial.eval_prod]
end Formalism.FourierDecayAlt.P.NFx3
