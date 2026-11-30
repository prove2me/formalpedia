-- Prove2me | solution 1 for Erdos274.biUnion_subtype_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:25.117686+00:00
-- url     : https://prove2.me/submissions/61b65aa2-a454-408d-b2e7-f5dc5dd7e077

module
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.BourbakiWitt
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]
omit [Finite G]
namespace Erdos274
theorem _root_.solution {κ : Type*} (J : Finset κ)
    (f : κ → Finset ℕ) [Fintype J] :
    (Finset.univ : Finset J).biUnion (fun j ↦ f j) = J.biUnion f := by
  ext d
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Subtype.exists,
    exists_prop]
end Erdos274
