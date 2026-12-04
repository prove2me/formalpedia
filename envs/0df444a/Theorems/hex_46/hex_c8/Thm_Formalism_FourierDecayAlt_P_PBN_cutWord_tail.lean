-- Prove2me | Theorems.hex_46.hex_c8.Thm_Formalism_FourierDecayAlt_P_PBN_cutWord_tail
-- name    : Formalism.FourierDecayAlt.P.PBN.cutWord_tail
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:28:04.096851+00:00
-- url     : https://prove2.me/theorems/46c8826f-61b5-5e84-91d1-ee3c72eaa1db
-- title:
--   PBN: cut Word tail
-- statement:
--   The PBN construction uses the cut Word tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeylCellAction.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeylCellAction.lean#L74-L76

import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_2b.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniRightIntegral
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_5b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBN
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.PBF

theorem Formalism.FourierDecayAlt.P.PBN.cutWord_tail {P : M.Par} {l0 : ℕ} {l : C.Letter} {w : List C.Letter} (h : KB.CutWord P l0 (l :: w)) :
    KB.CutWord P l0 w := by sorry
