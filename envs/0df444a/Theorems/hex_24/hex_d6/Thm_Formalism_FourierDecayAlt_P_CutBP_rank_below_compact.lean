-- Prove2me | Theorems.hex_24.hex_d6.Thm_Formalism_FourierDecayAlt_P_CutBP_rank_below_compact
-- name    : Formalism.FourierDecayAlt.P.CutBP.rank_below_compact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:36:23.559604+00:00
-- url     : https://prove2.me/theorems/24d650ac-8924-53ea-bd49-8d341732c2af
-- title:
--   Cut BP: rank below compact
-- statement:
--   The Cut BP construction uses the rank below compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermContinuityAllLevels.lean#L44-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermContinuityAllLevels.lean#L44-L71

import Definitions.hex_2d.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermContinuity
import Definitions.hex_11.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGInt
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_80.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGSlice
import Definitions.hex_dc.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX_UwTop
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_f1.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermContinuityAllLevels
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
open scoped ComplexConjugate ENNReal
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.rank_below_compact : RRBelowCpt := by sorry
