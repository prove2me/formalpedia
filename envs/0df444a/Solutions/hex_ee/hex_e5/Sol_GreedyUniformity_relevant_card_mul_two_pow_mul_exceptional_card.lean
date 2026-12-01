-- Prove2me | solution 1 for GreedyUniformity.relevant_card_mul_two_pow_mul_exceptional_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:17:17.75016+00:00
-- url     : https://prove2.me/submissions/563c9bb7-f986-4724-b982-f6d975ce2dad

module
public import Definitions.hex_c0.hex_ae.Def_GreedyUniformity_MixedSpiderRelevant
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Theorems.hex_54.hex_c5.Thm_GreedyUniformity_two_pow_mul_mixedSpiderFirstCenterPatternOrders_card
public import Theorems.hex_26.hex_11.Thm_GreedyUniformity_card_mul_firstInFinsetOrders_card
public import Theorems.hex_21.hex_c9.Thm_GreedyUniformity_mixedSpiderRelevant_card


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    (S : Finset (Fin k)) :
    (l + 2 * S.card + 1) *
        (2 ^ k * (mixedSpiderExceptionalOrders (l := l) S).card) =
      (vertexOrders (V := MixedSpiderVertex k l)).card := by
  let R := mixedSpiderRelevant (l := l) S
  let hR : R.Nonempty := mixedSpiderRelevant_nonempty S
  have hfirst :=
    card_mul_firstInFinsetOrders_card R hR center
      (center_mem_mixedSpiderRelevant S)
  have horient :=
    two_pow_mul_mixedSpiderFirstCenterPatternOrders_card
      (l := l) S S
  change (l + 2 * S.card + 1) *
      (2 ^ k *
        (mixedSpiderFirstCenterPatternOrders (l := l) S S).card) =
      (vertexOrders (V := MixedSpiderVertex k l)).card
  rw [horient]
  rw [← mixedSpiderRelevant_card (l := l) S]
  exact hfirst
end GreedyUniformity
