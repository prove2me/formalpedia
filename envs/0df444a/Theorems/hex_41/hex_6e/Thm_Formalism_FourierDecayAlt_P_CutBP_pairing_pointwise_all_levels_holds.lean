-- Prove2me | Theorems.hex_41.hex_6e.Thm_Formalism_FourierDecayAlt_P_CutBP_pairing_pointwise_all_levels_holds
-- name    : Formalism.FourierDecayAlt.P.CutBP.pairing_pointwise_all_levels_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:31:57.440637+00:00
-- url     : https://prove2.me/theorems/416e75a1-dd13-58f7-84dc-0e315a3ae4a9
-- title:
--   Cut BP: pairing pointwise all levels holds
-- statement:
--   The Cut BP construction uses the pairing pointwise all levels holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPairPtw.lean#L48-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPairPtw.lean#L48-L64

import Definitions.hex_9e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFId
import Definitions.hex_ed.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopPtw
import Definitions.hex_09.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPairPtw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutBP.pairing_pointwise_all_levels_holds : NFPairPtwAll := by sorry
