-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.actual_hypotheses_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T03:03:36.491659+00:00
-- url     : https://prove2.me/submissions/3326ad25-da78-4ad4-b78c-c18458c371fb

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_50.hex_a4.Thm_Formalism_FourierDecayAlt_P_NFx3_actualSHypOfParts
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
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
theorem solution : Formalism.FourierDecayAlt.NF.ActualSHypOfParts := by
  first
  | exact Formalism.FourierDecayAlt.P.NFx3.actualSHypOfParts
  | (intros; exact Formalism.FourierDecayAlt.P.NFx3.actualSHypOfParts)
  | (apply Formalism.FourierDecayAlt.P.NFx3.actualSHypOfParts <;> first | assumption | infer_instance)
