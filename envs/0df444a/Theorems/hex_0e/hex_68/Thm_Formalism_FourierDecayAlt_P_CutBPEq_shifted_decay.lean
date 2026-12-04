-- Prove2me | Theorems.hex_0e.hex_68.Thm_Formalism_FourierDecayAlt_P_CutBPEq_shifted_decay
-- name    : Formalism.FourierDecayAlt.P.CutBPEq.shifted_decay
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:31:49.238585+00:00
-- url     : https://prove2.me/theorems/0e68933c-d854-5114-a860-4a1fc69ae7aa
-- title:
--   Cut BPEq: shifted decay
-- statement:
--   The Cut BPEq construction uses the shifted decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutBPEqDecay.lean#L115-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutBPEqDecay.lean#L115-L136

import Definitions.hex_0a.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cut_BPEq
import Definitions.hex_a2.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCongrRight
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_5a.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBPEqDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBPEq
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.CutBP2
open scoped ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutBPEq.shifted_decay : FpmShDecay := by sorry
