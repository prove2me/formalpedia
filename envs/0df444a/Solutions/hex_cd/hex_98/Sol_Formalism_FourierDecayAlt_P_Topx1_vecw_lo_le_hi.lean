-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx1.vecw_lo_le_hi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:45:01.754745+00:00
-- url     : https://prove2.me/submissions/7176e6f0-9662-4a10-9bed-1e520f231fa5

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_05.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_gap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
open Finset
namespace Formalism.FourierDecayAlt.P.Topx1
theorem _root_.solution {Q : M.Par} (h : Q.OK) {i : ℕ} (hi : i ∈ Icc 1 (Q.k - 1)) : Q.lo i ≤ Q.hi i := by
  exact h.gap i hi
end Formalism.FourierDecayAlt.P.Topx1
