-- Prove2me | Theorems.hex_0b.hex_41.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_wt_add_def
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.wt_add_def
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:17:35.056172+00:00
-- url     : https://prove2.me/theorems/0b4174f7-8298-5295-aaa5-0e5754352cf0
-- title:
--   Inh: wt add def
-- statement:
--   The Inh construction uses the wt add def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L263-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L263-L263

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
variable {D : D7} {j : ℕ}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.wt_add_def (w w' : WeightFamilies.Wt D j) : w + w' = wadd w w' := by sorry
