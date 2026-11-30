-- Prove2me | solution 1 for Annulus.card_removedSet_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:06.143746+00:00
-- url     : https://prove2.me/submissions/8a46dd59-a5cc-4dcd-af00-b7d40623568d

module
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
open Classical
namespace Annulus
theorem _root_.solution (pairs : Finset (ι × ι)) :
    (removedSet pairs).card ≤ 2 * pairs.card := by
  unfold removedSet
  refine Finset.card_biUnion_le.trans ?_
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun p _ => Finset.card_le_two
end Annulus
