-- Prove2me | solution 1 for Erdos274.erdos_274.variants.solvable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:32:38.814694+00:00
-- url     : https://prove2.me/submissions/67b7f2ab-c2d8-4a7b-9e3a-de7ec9eb69cd

module
public import Definitions.hex_ab.hex_73.Def_Erdos274_KnownCases_Solvable_Step4
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_0a.hex_32.Def_Erdos274_KnownCases_Solvable
public import Theorems.hex_77.hex_66.Thm_Erdos274_herzog_schonheim_variants_solvable
public import Theorems.hex_3b.hex_75.Thm_Erdos274_exactCovering_cardinalMk_eq_of_index_eq


set_option autoImplicit true
@[expose] public section
public section
open scoped Pointwise Cardinal
open Erdos274
namespace Erdos274
namespace erdos_274.variants
theorem _root_.solution {G : Type*} [Group G]
    [Group.IsSolvable G] (hG : 1 < ENat.card G) {ι : Type*} [Fintype ι]
    (P : Group.ExactCovering G ι) (hι : 1 < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ #(P.parts i) = #(P.parts j) := by
  obtain ⟨i, j, hij, h⟩ := herzog_schonheim.variants.solvable hG hι P
  exact ⟨i, j, hij, exactCovering_cardinalMk_eq_of_index_eq P i j h⟩
end erdos_274.variants
end Erdos274
