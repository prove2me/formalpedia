-- Prove2me | Theorems.hex_28.hex_fa.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_sigW_m_snd
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.sigW_m_snd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:45:25.458348+00:00
-- url     : https://prove2.me/theorems/28fa1b32-530f-562e-8d52-7341b2509213
-- title:
--   Num: sig W m snd
-- statement:
--   The Num construction uses the sig W m snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/BaseDegreeAtLiftIndex.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/BaseDegreeAtLiftIndex.lean#L105-L106

import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Definitions.hex_68.hex_48.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_BaseDegreeAtLiftIndex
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
variable {D : D7}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.sigW_m_snd (D : D7) : (D.R.sigW D.R.m).2 = 0 := by sorry
