-- Prove2me | solution 1 for Erdos274.QuotientShadow.card_ptsOf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:21:01.870341+00:00
-- url     : https://prove2.me/submissions/5979818b-cbf0-4147-86d8-15336fc47f5a

module
public import Definitions.hex_fe.hex_c3.Def_Erdos274_Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Definitions.hex_ce.hex_58.Def_Erdos274_ExactCovering_Cells
public import Theorems.hex_c1.hex_f8.Thm_Erdos274_NormaliserSlice_eq_of_mem_cell
public import Theorems.hex_c9.hex_ee.Thm_Erdos274_MassForm_mem_cell
public import Theorems.hex_b0.hex_7a.Thm_Erdos274_MassForm_card_cell

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
open scoped Pointwise
universe u v
open Erdos274.QuotientShadow
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable [Fintype G] (C : Group.ExactCovering G ι)
namespace Erdos274.QuotientShadow
theorem _root_.solution (T : Finset ι) : (ptsOf C T).card = ∑ i ∈ T, Nat.card (C.parts i) := by
  classical
  unfold ptsOf
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ MassForm.card_cell C i
  intro i _ j _ hij
  change Disjoint (MassForm.cell C i) (MassForm.cell C j)
  rw [Finset.disjoint_left]
  intro x hxi hxj
  exact hij (NormaliserSlice.eq_of_mem_cell C
    ((MassForm.mem_cell C).mp hxi) ((MassForm.mem_cell C).mp hxj))
end Erdos274.QuotientShadow
