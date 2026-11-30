-- Prove2me | Theorems.hex_0a.hex_c7.Thm_Formalism_MainNotions_GapDS_thrE_le_thrX
-- name    : Formalism.MainNotions.GapDS.thrE_le_thrX
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:58:57.008456+00:00
-- url     : https://prove2.me/theorems/0ac74203-ab24-58cd-84a5-c1c3a824cd1b
-- title:
--   Gap DS: thr E le thr X
-- statement:
--   The Gap DS construction uses the thr E le thr X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeLitG.lean#L174-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeLitG.lean#L174-L196

import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Definitions.hex_17.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DegreeL2RangeHypothesis
import Definitions.hex_51.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionChange
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_2a.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeGapDS
import Definitions.hex_2a.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyFormalDegreeLowerBound
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Finset
open scoped InnerProductSpace ContDiff Convolution
open Formalism Formalism.MainNotions Formalism.MainNotions.GapDS
open Formalism.MainNotions.PlaceDegreeData

theorem Formalism.MainNotions.GapDS.thrE_le_thrX {n : ℕ} (ε : Fin n → Bool) : thrE ε ≤ thrX ε := by sorry
