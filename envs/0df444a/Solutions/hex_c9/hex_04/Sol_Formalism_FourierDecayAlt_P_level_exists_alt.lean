-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.level_exists_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:16:39.259593+00:00
-- url     : https://prove2.me/submissions/50aae51e-b550-421f-a774-da479d77d0bc

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_f2.hex_5b.Thm_Formalism_FourierDecayAlt_P_MAx1_levelExists
import Theorems.hex_b3.hex_c9.Thm_Formalism_FourierDecayAlt_P_Mx2_levelExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MAx1
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.LevelExistsD := by
  intro P D hD
  have : Fact (D.Laws P.TT) := ⟨hD⟩
  exact levelExists P D
end Formalism.FourierDecayAlt.P
