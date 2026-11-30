-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.first_theta_properties_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:12:26.775395+00:00
-- url     : https://prove2.me/submissions/e44c808a-cc0b-4f19-9717-776ac098314a

import Definitions.hex_ab.hex_83.Def_Formalism_HermitianCurvature_BlockKernelPropertiesOfSteps
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
import Definitions.hex_82.hex_b1.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_LowUniMulVecELast
import Definitions.hex_27.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelPropertiesOfHypotheses
import Theorems.hex_08.hex_a0.Thm_Formalism_FourierDecayAlt_P_A5x6_first_theta_equality_of_kernel_facts
import Theorems.hex_00.hex_22.Thm_Formalism_FourierDecayAlt_P_A5x6_first_theta_eq_of_equality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.A5 Matrix
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open A5x6
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.A5.SingleBlockThetaOfSteps := by
  unfold Formalism.FourierDecayAlt.A5.SingleBlockThetaOfSteps
  intro hPer hGram hPars hSup hBD _
  have h := first_theta_equality_of_kernel_facts hPer hGram hPars hSup hBD
  exact ⟨first_theta_eq_of_equality h, h⟩
end Formalism.FourierDecayAlt.P
