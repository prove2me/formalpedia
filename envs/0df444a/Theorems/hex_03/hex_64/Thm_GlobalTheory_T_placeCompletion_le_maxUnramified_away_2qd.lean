-- Prove2me | Theorems.hex_03.hex_64.Thm_GlobalTheory_T_placeCompletion_le_maxUnramified_away_2qd
-- name    : GlobalTheory.T.placeCompletion_le_maxUnramified_away_2qd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:33:39.836406+00:00
-- url     : https://prove2.me/theorems/0364d4af-dd0e-5587-8600-0e1d564b3356
-- title:
--   T: place Completion le max Unramified away 2qd
-- statement:
--   The T construction uses the place Completion le max Unramified away 2qd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PlaceCompletionLeMaxUnramifiedAway2qdStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PlaceCompletionLeMaxUnramifiedAway2qdStatement.lean#L9-L10

import Mathlib
import Definitions.hex_3f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceCompletionLeMaxUnramifiedAway2qd
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_49.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceCompletionLeMaxUnramifiedAway2qdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.N
open scoped Pointwise
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.placeCompletion_le_maxUnramified_away_2qd : ∀ {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} (nbr : Br.NBr N) (i : N.Loc) (w : HeightOneSpectrum (𝓞 H.E)) (hw : w ∈ placesOver H.E (N.l i)), N.l i ∉ H.small → N.l i ≠ H.q → N.l i ≠ H.d → (nbr i w hw).Kw.1 ≤ Loc.MaximalUnramifiedExtension (N.l i) := by sorry
