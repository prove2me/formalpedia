-- Prove2me | Theorems.hex_0c.hex_c8.Thm_Formalism_FourierDecayAlt_P_CutBP_xD_dil
-- name    : Formalism.FourierDecayAlt.P.CutBP.xD_dil
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:48:26.17447+00:00
-- url     : https://prove2.me/theorems/0cc810b3-ea97-5a80-bd6d-75d0c421041a
-- title:
--   Cut BP: x D dil
-- statement:
--   The Cut BP construction uses the x D dil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFCutSup.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFCutSup.lean#L9-L17

import Definitions.hex_21.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomPtw
import Definitions.hex_b1.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCutSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Filter Topology
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.xD_dil (φ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    xD (fun y => φ (y / ε)) = fun x => xD φ (x / ε) := by sorry
