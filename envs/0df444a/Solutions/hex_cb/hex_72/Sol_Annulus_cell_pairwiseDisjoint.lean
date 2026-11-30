-- Prove2me | solution 1 for Annulus.cell_pairwiseDisjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:18.879648+00:00
-- url     : https://prove2.me/submissions/cec0f615-176d-4436-82af-a45b9caf06f3

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) (S : Finset ι) :
    (↑S.powerset : Set (Finset ι)).PairwiseDisjoint (cell P S) := by
  intro A hA B hB hAB
  rw [Function.onFun, Set.disjoint_left]
  intro y hyA hyB
  simp only [Finset.coe_powerset, mem_preimage, mem_powerset_iff, Finset.coe_subset] at hA hB
  obtain ⟨k, hk⟩ : ∃ k, ¬(k ∈ A ↔ k ∈ B) := by
    by_contra h; push_neg at h; exact hAB (Finset.ext h)
  have hab := (P k).a_le_b
  by_cases hkA : k ∈ A
  · have hkB : k ∉ B := fun h => hk ⟨fun _ => h, fun _ => hkA⟩
    have h1 := (hyA.2 k (hA hkA)).1 hkA
    have h2 := (hyB.2 k (hA hkA)).2 hkB
    linarith
  · have hkB : k ∈ B := by
      by_contra h; exact hk ⟨fun h' => absurd h' hkA, fun h' => absurd h' h⟩
    have h1 := (hyA.2 k (hB hkB)).2 hkA
    have h2 := (hyB.2 k (hB hkB)).1 hkB
    linarith
end Annulus
