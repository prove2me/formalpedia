-- Prove2me | Theorems.hex_27.hex_56.Thm_Formalism_FourierDecayAlt_P_CutMP_residue_second_move_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.residue_second_move_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:30:53.999235+00:00
-- url     : https://prove2.me/theorems/2756dc8c-56b1-550d-b685-4987510412e4
-- title:
--   Cut MP: residue second move holds
-- statement:
--   The Cut MP construction uses the residue second move holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepB.lean#L301-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepB.lean#L301-L373

import Definitions.hex_1f.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepBRules
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_dd.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasDerivAtNormPow
import Definitions.hex_c8.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.PBN.MC Formalism.FourierDecayAlt.P.CutMP.StepB
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.residue_second_move_holds : JDRStepB := by sorry
