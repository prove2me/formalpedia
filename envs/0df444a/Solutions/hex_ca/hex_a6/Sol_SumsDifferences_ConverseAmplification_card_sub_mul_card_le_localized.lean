-- Prove2me | solution 1 for SumsDifferences.ConverseAmplification.card_sub_mul_card_le_localized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:35:34.953848+00:00
-- url     : https://prove2.me/submissions/f1df59b9-7d83-4392-b24c-6203fc1b80c4

module
public import Mathlib
public import Definitions.hex_82.hex_3b.Def_SumDifference_ThetaDefs
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Theorems.hex_be.hex_72.Thm_SumsDifferences_ConverseAmplification_card_sub_mul_card_le_localized_const

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.ConverseAmplification
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
namespace SumsDifferences.ConverseAmplification
theorem _root_.solution (A B D : Finset G) (hD : D.Nonempty) {lam : ℝ}
    (hlam : 1 ≤ lam)
    (hpair : ∀ X ⊆ A, ∀ t : G, X ⊆ t +ᵥ (D - D) → (#(X - B) : ℝ) ≤ (#(X + B) : ℝ) ^ lam) :
    (#(A - B) : ℝ) * #D ≤
      (#(D - D - B) : ℝ) ^ (1 - 1 / lam) * #(A + B) * #(D - D + D - B) := by
  have := card_sub_mul_card_le_localized_const A B D hD hlam one_pos
    (fun X hX t ht => by rw [one_mul]; exact hpair X hX t ht)
  rwa [Real.one_rpow, one_mul] at this
end SumsDifferences.ConverseAmplification
