-- Prove2me | Theorems.hex_03.hex_ea.Thm_Formalism_MainNotions_Gaps_FR_fibreDim_pos
-- name    : Formalism.MainNotions.Gaps.FR.fibreDim_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:15:39.44915+00:00
-- url     : https://prove2.me/theorems/03ea318f-7523-5959-a3a6-2d45d3eb167e
-- title:
--   FR: fibre Dim pos
-- statement:
--   The FR construction uses the fibre Dim pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/FibreRankGat.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/FibreRankGat.lean#L32-L32

import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
import Definitions.hex_46.hex_88.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FibreRankGat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.FR
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings Formalism.MainNotions.G Formalism.FrobeniusOrbits Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂.NZ
variable {R : Ranks} {Tau : Type} [Fintype Tau] (hc : Tau → HCParam R)

theorem Formalism.MainNotions.Gaps.FR.fibreDim_pos : 0 < fibreDim hc := by sorry
