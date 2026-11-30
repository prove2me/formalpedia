-- Prove2me | solution 1 for Erdos274.SevenJoin.loc_dvd_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:59:32.027711+00:00
-- url     : https://prove2.me/submissions/2c3a48ef-4abe-4501-902b-3aeefd4e7696

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
omit [Fintype G]
namespace Erdos274.SevenJoin
theorem _root_.solution (j : κ) : loc C F j ∣ Nat.card G :=
  (Subgroup.relIndex_dvd_card _ _).trans (Subgroup.card_subgroup_dvd_card F)
end Erdos274.SevenJoin
