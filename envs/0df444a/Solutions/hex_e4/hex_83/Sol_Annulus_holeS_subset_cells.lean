-- Prove2me | solution 1 for Annulus.holeS_subset_cells
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:16.642322+00:00
-- url     : https://prove2.me/submissions/2afa9665-a98d-4025-bef5-8bb8e3f96459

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
    holeS P S ⊆ ⋃ A ∈ S.powerset, cell P S A := by
  classical
  intro y hy
  obtain ⟨hy1, hy2⟩ := hy
  simp only [mem_iUnion, not_exists] at hy2
  simp only [mem_iUnion]
  refine ⟨S.filter fun k => inner ℝ y (P k).n < (P k).a, Finset.mem_powerset.2
    (Finset.filter_subset _ _), mem_ball_zero_iff.1 hy1, fun k hk => ⟨fun hkA => ?_, fun hkA => ?_⟩⟩
  · exact (Finset.mem_filter.1 hkA).2
  · have h1 : (P k).a ≤ inner ℝ y (P k).n := by
      by_contra h; push_neg at h; exact hkA (Finset.mem_filter.2 ⟨hk, h⟩)
    by_contra h2; push_neg at h2
    exact hy2 k hk ⟨h1, h2⟩
end Annulus
