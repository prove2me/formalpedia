-- Prove2me | Theorems.hex_29.hex_76.Thm_GlobalTheory_bridge_field_le_unramified
-- name    : GlobalTheory.bridge_field_le_unramified
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:42:58.047728+00:00
-- url     : https://prove2.me/theorems/2976500a-55cd-408b-82b0-8ef87904e557
-- title:
--   Global Theory: bridge field le unramified
-- statement:
--   The Global Theory construction uses the bridge field le unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PlaceCompletionLeMaxUnramifiedAway2qd.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PlaceCompletionLeMaxUnramifiedAway2qd.lean#L12-L21

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HostFieldPadicEmbeddingMemMaxUnramifiedStatement
import Definitions.hex_88.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicAlgClFiniteDenseEqAdjoinStatement
import Definitions.hex_3f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceCompletionLeMaxUnramifiedAway2qd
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
open GlobalTheory

theorem GlobalTheory.bridge_field_le_unramified : ∀ {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
    {N : NData R H what₂} (nbr : Br.NBr N) (i : N.Loc) (w : HeightOneSpectrum (𝓞 H.E))
    (hw : w ∈ placesOver H.E (N.l i)),
    N.l i ∉ H.small → N.l i ≠ H.q → N.l i ≠ H.d → (nbr i w hw).Kw.1 ≤ Loc.MaximalUnramifiedExtension (N.l i) := by sorry
