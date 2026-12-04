-- Prove2me | Theorems.hex_3e.hex_c6.Thm_Formalism_FourierDecayAlt_P_PBO_decayUnifOfHeads
-- name    : Formalism.FourierDecayAlt.P.PBO.decayUnifOfHeads
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:36:51.374297+00:00
-- url     : https://prove2.me/theorems/3ec695c2-b512-5ee4-a5b4-521c160b961e
-- title:
--   PBO: decay Unif Of Heads
-- statement:
--   The PBO construction uses the decay Unif Of Heads property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UniformDecayOfParts.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UniformDecayOfParts.lean#L14-L15

import Definitions.hex_46.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormFsvSubOnePow
import Definitions.hex_b2.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDifferenceForm
import Definitions.hex_3c.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UniformDecayOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBO
open Formalism.FourierDecayAlt

theorem Formalism.FourierDecayAlt.P.PBO.decayUnifOfHeads : DecayUnifOfHeads := by sorry
