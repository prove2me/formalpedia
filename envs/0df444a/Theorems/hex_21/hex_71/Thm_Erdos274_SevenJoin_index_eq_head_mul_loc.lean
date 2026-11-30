-- Prove2me | Theorems.hex_21.hex_71.Thm_Erdos274_SevenJoin_index_eq_head_mul_loc
-- name    : Erdos274.SevenJoin.index_eq_head_mul_loc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:13.334022+00:00
-- url     : https://prove2.me/theorems/2171aef3-116c-44cb-bf80-6ea520a7fe08
-- title:
--   Seven Join: index eq head mul loc
-- statement:
--   **`[G : Hⱼ] = hⱼ·ℓⱼ`**, the second isomorphism theorem in index form.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L87-L102
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L87-L102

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
variable [F.Normal]

theorem Erdos274.SevenJoin.index_eq_head_mul_loc (j : κ) : (C.parts j).index = head C F j * loc C F j := by sorry
