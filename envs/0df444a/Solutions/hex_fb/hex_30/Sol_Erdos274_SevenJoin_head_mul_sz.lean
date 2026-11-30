-- Prove2me | solution 1 for Erdos274.SevenJoin.head_mul_sz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:14.687811+00:00
-- url     : https://prove2.me/submissions/ae497c58-6939-4aca-a302-99b6aad5ab08

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Theorems.hex_bc.hex_8c.Thm_Erdos274_QuotientShadow_sz_dvd_index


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
variable [F.Normal]
namespace Erdos274.SevenJoin
theorem _root_.solution (j : κ) : head C F j * sz C F j = F.index :=
  Nat.div_mul_cancel (sz_dvd_index C F j)
end Erdos274.SevenJoin
