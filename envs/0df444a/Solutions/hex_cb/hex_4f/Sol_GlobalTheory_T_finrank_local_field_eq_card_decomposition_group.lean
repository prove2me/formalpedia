-- Prove2me | solution 1 for GlobalTheory.T.finrank_local_field_eq_card_decomposition_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:23:07.489793+00:00
-- url     : https://prove2.me/submissions/df8e8b47-f4af-41fc-a3d0-4180b2474547

import Mathlib
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankLocalFieldEqCardDecompositionGroup
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_38.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankLocalFieldEqCardDecompositionGroupStatement
import Theorems.hex_8e.hex_54.Thm_GlobalTheory_LocStab_finrank_adjoin_range_eq_card_stabilizer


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [NumberField E] (c : E →+* PadicAlgCl l) [IsGalois ℚ E] (v : HeightOneSpectrum (𝓞 E)), (∀ x : 𝓞 E, x ∈ v.asIdeal ↔ ‖c (x : E)‖ < 1) → Module.finrank ℚ_[l] (IntermediateField.adjoin ℚ_[l] (Set.range c)) = Nat.card (MulAction.stabilizer (E ≃ₐ[ℚ] E) v.asIdeal) := by
  first | exact @GlobalTheory.LocStab.finrank_adjoin_range_eq_card_stabilizer | exact GlobalTheory.LocStab.finrank_adjoin_range_eq_card_stabilizer | (intros; apply GlobalTheory.LocStab.finrank_adjoin_range_eq_card_stabilizer <;> assumption)
end _root_.GlobalTheory.T
