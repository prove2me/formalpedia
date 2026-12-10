-- Prove2me | Theorems.hex_3e.hex_13.Thm_GlobalTheory_T_typeBound_of_largeGap_discreteSeries_bessel
-- name    : GlobalTheory.T.typeBound_of_largeGap_discreteSeries_bessel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T05:19:08.124021+00:00
-- url     : https://prove2.me/theorems/3e13ae98-ddc2-561d-93e1-57dad5cb76b2
-- title:
--   T: type Bound of large Gap discrete Series bessel
-- statement:
--   The T construction uses the type Bound of large Gap discrete Series bessel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TypePOfLargeGapDiscreteSeriesBesselStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TypePOfLargeGapDiscreteSeriesBesselStatement.lean#L6-L7

import Mathlib
import Definitions.hex_44.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TypePOfLargeGapDiscreteSeriesBessel
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_88.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsPos
import Definitions.hex_39.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TypePOfLargeGapDiscreteSeriesBesselStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.typeBound_of_largeGap_discreteSeries_bessel : GlobalTheory.GapIn.Hyp → Formalism.L2.SG.LocWSOf.BesselOfW → Formalism.L2.SG.RowsPos.TypeP := by sorry
