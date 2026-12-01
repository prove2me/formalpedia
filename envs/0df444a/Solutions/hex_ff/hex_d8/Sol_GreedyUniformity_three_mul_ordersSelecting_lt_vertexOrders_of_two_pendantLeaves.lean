-- Prove2me | solution 1 for GreedyUniformity.three_mul_ordersSelecting_lt_vertexOrders_of_two_pendantLeaves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:04:24.529682+00:00
-- url     : https://prove2.me/submissions/ab6d4926-9b32-49b1-b3ab-1afb8ea436ef

module
public import Definitions.hex_08.hex_0c.Def_GreedyUniformity_Marginal
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
public import Theorems.hex_ac.hex_db.Thm_GreedyUniformity_ordersSelecting_ssubset_firstOfThree_of_two_pendantLeaves
public import Theorems.hex_39.hex_e1.Thm_GreedyUniformity_mem_pendantLeaves_iff
public import Theorems.hex_d8.hex_52.Thm_GreedyUniformity_three_mul_firstOfThreeOrders_card


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution
    {y z x₁ x₂ : V} (hyz : G.Adj y z)
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hx₁ : x₁ ∈ pendantLeaves G y z)
    (hx₂ : x₂ ∈ pendantLeaves G y z)
    (hxne : x₁ ≠ x₂) :
    3 * (ordersSelecting G y).card < (vertexOrders (V := V)).card := by
  have hyx₁ : y ≠ x₁ := ((mem_pendantLeaves_iff G).1 hx₁ |>.2).ne
  have hyx₂ : y ≠ x₂ := ((mem_pendantLeaves_iff G).1 hx₂ |>.2).ne
  have hlt :
      (ordersSelecting G y).card <
        (firstOfThreeOrders y x₁ x₂).card :=
    Finset.card_lt_card
      (ordersSelecting_ssubset_firstOfThree_of_two_pendantLeaves
        G hyz hleaf hx₁ hx₂)
  have htriple :=
    three_mul_firstOfThreeOrders_card hyx₁ hyx₂ hxne
  calc
    3 * (ordersSelecting G y).card <
        3 * (firstOfThreeOrders y x₁ x₂).card := by
      omega
    _ = (vertexOrders (V := V)).card := htriple
end GreedyUniformity
