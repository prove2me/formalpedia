-- Prove2me | Theorems.hex_0a.hex_61.Thm_Formalism_FourierDecayAlt_P_Ux5_det_Rn
-- name    : Formalism.FourierDecayAlt.P.Ux5.det_Rn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T16:30:27.126511+00:00
-- url     : https://prove2.me/theorems/0a610acd-349a-4dda-af19-9334681ae33f
-- title:
--   Ux5: det Rn
-- statement:
--   The Ux5 construction uses the det Rn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/Block3MulBlocks.lean#L607-L610
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/Block3MulBlocks.lean#L607-L610

import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_a1.hex_7a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DetNormLe
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.QuantumDeterminants
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Ux5
variable {k j ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.Ux5.det_Rn (x : RC k j ρ) : (Rn k j ρ x).det = 1 := by sorry
