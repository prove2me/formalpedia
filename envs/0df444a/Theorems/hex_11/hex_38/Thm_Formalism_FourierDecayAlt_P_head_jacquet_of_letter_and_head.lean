-- Prove2me | Theorems.hex_11.hex_38.Thm_Formalism_FourierDecayAlt_P_head_jacquet_of_letter_and_head
-- name    : Formalism.FourierDecayAlt.P.head_jacquet_of_letter_and_head
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:28:07.427896+00:00
-- url     : https://prove2.me/theorems/1138896a-fe6a-45cf-8139-1e70faa30726
-- title:
--   P: head jacquet of letter and head
-- statement:
--   The P construction uses the head jacquet of letter and head property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadJacquetOfLetterAndHead.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadJacquetOfLetterAndHead.lean#L11-L12

import Definitions.hex_5b.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadJOf
import Definitions.hex_76.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActOneVariableSmul
import Definitions.hex_80.hex_77.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WordInd
import Definitions.hex_15.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZOnly
import Definitions.hex_f3.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocOfSmoothOnH
import Definitions.hex_a7.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadJacquetOfLetterAndHead
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.head_jacquet_of_letter_and_head (hHL : LevelPointCoordinates.HeadLetter) (hB : LevelPointCoordinates.HeadBridge) : LevelPointCoordinates.HeadJ := by sorry
