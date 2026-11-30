-- Prove2me | Theorems.hex_33.hex_61.Thm_Erdos274_HallRestriction_exists_mem_coset
-- name    : Erdos274.HallRestriction.exists_mem_coset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:08.114943+00:00
-- url     : https://prove2.me/theorems/3361e3ee-79b6-5b5f-9248-6632b32dd24b
-- title:
--   Hall Restriction: exists mem coset
-- statement:
--   Every left coset of `X` meets `K`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/HallRestriction.lean#L156-L168
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/HallRestriction.lean#L156-L168

module
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
set_option autoImplicit true
@[expose] public section
public section
universe u v
open Erdos274
open Erdos274.HallRestriction
open MulAction Finset
open scoped Pointwise
variable {G : Type u} [Group G]
variable [Finite G]

theorem Erdos274.HallRestriction.exists_mem_coset {K X : Subgroup G} (h : X.relIndex K = X.index) (g : G) :
    ∃ y : G, y ∈ K ∧ y ∈ g • (X : Set G) := by sorry
