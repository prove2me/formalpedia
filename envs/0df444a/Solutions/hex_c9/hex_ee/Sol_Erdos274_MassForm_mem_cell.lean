-- Prove2me | solution 1 for Erdos274.MassForm.mem_cell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:18.019577+00:00
-- url     : https://prove2.me/submissions/d110498b-ce2f-4a1d-898a-654e7ffd9ae7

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
open Erdos274.MassForm
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable [Fintype G] (C : Group.ExactCovering G ι)
namespace Erdos274.MassForm
theorem _root_.solution {i : ι} {x : G} : x ∈ cell C i ↔ x ∈ C.reps i • (C.parts i : Set G) := by
  classical
  simp [cell]
end Erdos274.MassForm
