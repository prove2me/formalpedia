-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.generic_pairs_tsum_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:02:07.115142+00:00
-- url     : https://prove2.me/submissions/56a5f076-2fe8-416b-8ad2-cdfb3ca44ea8

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters
import Theorems.hex_e7.hex_28.Thm_Formalism_MainNotions_BridgeLemma_tsum_split_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u u' : D.what₂.Word)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (hs : Summable (fun p : D.s.Pair u u' => ‖D.s.pval p‖))
    (h3 : ∀ p : D.s.Pair u u', D.s.Gterm (D.s.pfst p) ≠ 0 → D.s.Gterm (D.s.psnd p) ≠ 0 → 1 ≤ D.s.s0 p) :
    ∑' p : pairsIn D.s (famG D.s (u := u) (u' := u')), D.s.pval p.1 =
      ∑' p : genericLoopPairs D u u', D.s.pval p.1 + ∑' p : scalG D u u', D.s.pval p.1 := by
  refine tsum_split_two (fun p => D.s.pval p) hs.of_norm _ _ _ (fun p => ?_)
  by_cases hp : p ∈ pairsIn D.s (famG D.s (u := u) (u' := u'))
  · have hg1 : D.s.generic (D.s.pfst p) := hp.1.2.2
    have hg2 : D.s.generic (D.s.psnd p) := hp.2.2.2
    have hG1 : D.s.Gterm (D.s.pfst p) ≠ 0 := hp.1.2.1
    have hG2 : D.s.Gterm (D.s.psnd p) ≠ 0 := hp.2.2.1
    have h1 := h3 p hG1 hG2
    by_cases hsc : scalarP D.s p
    · have hl : ¬ loopP D.s p := by
        rintro ⟨_, _, h | h⟩
        · have := hsc.2.2.1; omega
        · exact h.2.2.2 hsc.2.2.2
      have m1 : p ∉ genericLoopPairs D u u' := fun h => hl h.2
      have m2 : p ∈ scalG D u u' := ⟨hp, hsc⟩
      rw [Set.indicator_of_mem hp, Set.indicator_of_notMem m1, Set.indicator_of_mem m2, zero_add]
    · have hl : loopP D.s p := by
        refine ⟨hG1, hG2, ?_⟩
        by_cases h2 : 2 ≤ D.s.s0 p
        · exact Or.inl h2
        · refine Or.inr ⟨hg1, hg2, by omega, fun h => hsc ⟨hg1, hg2, by omega, h⟩⟩
      have m1 : p ∈ genericLoopPairs D u u' := ⟨hp, hl⟩
      have m2 : p ∉ scalG D u u' := fun h => hsc h.2
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem m1, Set.indicator_of_notMem m2, add_zero]
  · have m1 : p ∉ genericLoopPairs D u u' := fun h => hp h.1
    have m2 : p ∉ scalG D u u' := fun h => hp h.1
    rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem m1, Set.indicator_of_notMem m2, add_zero]
end Formalism.MainNotions.BridgeLemma
