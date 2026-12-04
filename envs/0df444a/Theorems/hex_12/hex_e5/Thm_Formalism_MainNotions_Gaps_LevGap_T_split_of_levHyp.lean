-- Prove2me | Theorems.hex_12.hex_e5.Thm_Formalism_MainNotions_Gaps_LevGap_T_split_of_levHyp
-- name    : Formalism.MainNotions.Gaps.LevGap.T_split_of_levHyp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:53:07.606155+00:00
-- url     : https://prove2.me/theorems/12e5c4b4-617e-51e9-8a1e-198ae28e5f33
-- title:
--   Lev Gap: T split of lev Hyp
-- statement:
--   The Lev Gap construction uses the T split of lev Hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapSplit.lean#L392-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapSplit.lean#L392-L395

import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped Pointwise

theorem Formalism.MainNotions.Gaps.LevGap.T_split_of_levHyp {R : Ranks} (H : Host R) (T : ℕ) (pz : 𝓞 H.E) (piG : Fin 2 → 𝓞 H.E)
    (h : LevHyp H T pz piG) :
    {w : HeightOneSpectrum (𝓞 H.E) | ((T : ℕ) : 𝓞 H.E) ∈ w.asIdeal}.ncard = Module.finrank ℚ H.E := by sorry
