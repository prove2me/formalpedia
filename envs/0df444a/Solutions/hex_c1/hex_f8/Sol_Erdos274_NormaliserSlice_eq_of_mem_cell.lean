-- Prove2me | solution 1 for Erdos274.NormaliserSlice.eq_of_mem_cell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:25.420804+00:00
-- url     : https://prove2.me/submissions/7e37742d-eccc-416b-ac80-4e0567b0c43d

module
public import Definitions.hex_fe.hex_c3.Def_Erdos274_Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Definitions.hex_ce.hex_58.Def_Erdos274_ExactCovering_Cells

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
open scoped Pointwise
universe u v
open Erdos274.NormaliserSlice
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable (C : Group.ExactCovering G ι)
namespace Erdos274.NormaliserSlice
theorem _root_.solution {i j : ι} {x : G} (hi : x ∈ C.reps i • (C.parts i : Set G))
    (hj : x ∈ C.reps j • (C.parts j : Set G)) : i = j := by
  by_contra hij
  exact Set.disjoint_left.mp (C.disjoint (Set.mem_univ i) (Set.mem_univ j) hij) hi hj
end Erdos274.NormaliserSlice
