-- Prove2me | Theorems.hex_3b.hex_75.Thm_Erdos274_exactCovering_cardinalMk_eq_of_index_eq
-- name    : Erdos274.exactCovering_cardinalMk_eq_of_index_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:53.245676+00:00
-- url     : https://prove2.me/theorems/3b75b2c7-8d6d-4d2e-a12e-50f360595e07
-- title:
--   Erdos274: exact Covering cardinal Mk eq of index eq
-- statement:
--   Equal indices of two parts of an exact finite coset cover imply equal
--   cardinalities, even when the ambient group is infinite. The finite common-core
--   quotient transfers the equality, and the kernel factor is common to both parts.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Counting/Volume.lean#L139-L146
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Counting/Volume.lean#L139-L146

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

theorem Erdos274.exactCovering_cardinalMk_eq_of_index_eq {G : Type u} [Group G]
    {ι : Type v} [Fintype ι] (P : Group.ExactCovering G ι) (i j : ι)
    (h : (P.parts i).index = (P.parts j).index) :
    #(P.parts i) = #(P.parts j) := by sorry
