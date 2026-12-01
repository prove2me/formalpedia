-- Prove2me | solution 1 for GreedyUniformity.three_mul_firstOfThreeOrders_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:57:57.800271+00:00
-- url     : https://prove2.me/submissions/791a31ee-c4de-43d7-80ab-73ee3ed5d1b7

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Theorems.hex_08.hex_e9.Thm_GreedyUniformity_firstOfThreeOrders_swap_tail
public import Theorems.hex_80.hex_a7.Thm_GreedyUniformity_firstOfThreeOrders_card_swap_first_second
public import Theorems.hex_17.hex_3d.Thm_GreedyUniformity_vertexOrders_partition_firstOfThree

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 * (firstOfThreeOrders a b c).card =
      (vertexOrders (V := V)).card := by
  have hpart := vertexOrders_partition_firstOfThree
    (a := a) (b := b) (c := c) hab hac hbc
  have habc := firstOfThreeOrders_card_swap_first_second
    (a := a) (b := b) (c := c) hab hac hbc
  have hacard :
      (firstOfThreeOrders a b c).card =
        (firstOfThreeOrders c a b).card := by
    calc
      (firstOfThreeOrders a b c).card =
          (firstOfThreeOrders a c b).card := by
            rw [firstOfThreeOrders_swap_tail]
      _ = (firstOfThreeOrders c a b).card :=
        firstOfThreeOrders_card_swap_first_second
          (a := a) (b := c) (c := b) hac hab hbc.symm
  omega
end GreedyUniformity
