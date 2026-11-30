-- Prove2me | solution 1 for Erdos274.subgroup_natCard_eq_iff_index_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:06:55.063816+00:00
-- url     : https://prove2.me/submissions/980b264c-c4be-44d7-8352-185b2ff90479

module
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Definitions.hex_c0.hex_56.Def_Erdos274_ExactCovering_Fibers
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume

set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] [Finite G] {ι : Type v} [Fintype ι]
namespace Erdos274
theorem _root_.solution (H K : Subgroup G) :
    Nat.card H = Nat.card K ↔ H.index = K.index := by
  constructor
  · intro hcard
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H))
    calc
      Nat.card H * H.index = Nat.card G := H.card_mul_index
      _ = Nat.card K * K.index := K.card_mul_index.symm
      _ = Nat.card H * K.index := by rw [hcard]
  · intro hindex
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)
    calc
      H.index * Nat.card H = Nat.card G := H.index_mul_card
      _ = K.index * Nat.card K := K.index_mul_card.symm
      _ = H.index * Nat.card K := by rw [hindex]
end Erdos274
