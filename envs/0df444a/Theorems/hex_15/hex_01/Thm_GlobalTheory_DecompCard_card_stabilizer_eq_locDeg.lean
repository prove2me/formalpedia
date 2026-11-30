-- Prove2me | Theorems.hex_15.hex_01.Thm_GlobalTheory_DecompCard_card_stabilizer_eq_locDeg
-- name    : GlobalTheory.DecompCard.card_stabilizer_eq_locDeg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:06:00.682508+00:00
-- url     : https://prove2.me/theorems/15014a57-5f95-5e72-87a1-1177951a5849
-- title:
--   Decomp Card: card stabilizer eq loc Deg
-- statement:
--   The Decomp Card construction uses the card stabilizer eq loc Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardDecompositionGroupEqLocalDegree.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardDecompositionGroupEqLocalDegree.lean#L9-L25

import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_be.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardDecompositionGroupEqLocalDegree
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
open GlobalTheory GlobalTheory.DecompCard

theorem GlobalTheory.DecompCard.card_stabilizer_eq_locDeg : ∀ (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (v w : HeightOneSpectrum (𝓞 E)), v ∈ placesOver E l → w ∈ placesOver E l →
    Nat.card (MulAction.stabilizer (E ≃ₐ[ℚ] E) v.asIdeal) = locDeg E w := by sorry
