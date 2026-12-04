-- Prove2me | Theorems.hex_31.hex_c5.Thm_Formalism_FourierDecayAlt_P_CutBP_unfolding_top_term_holds
-- name    : Formalism.FourierDecayAlt.P.CutBP.unfolding_top_term_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:32:06.84498+00:00
-- url     : https://prove2.me/theorems/31c50168-2a50-5432-a2e2-609eb53cd465
-- title:
--   Cut BP: unfolding top term holds
-- statement:
--   The Cut BP construction uses the unfolding top term holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopDomPtw.lean#L77-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopDomPtw.lean#L77-L95

import Definitions.hex_1b.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDom
import Definitions.hex_21.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomPtw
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

theorem Formalism.FourierDecayAlt.P.CutBP.unfolding_top_term_holds : NFUnfoldTop := by sorry
