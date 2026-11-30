-- Prove2me | solution 1 for Annulus.side_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:00.419194+00:00
-- url     : https://prove2.me/submissions/ff4bc6ba-4258-44c4-92b9-ab352673a6b6

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_60.hex_5e.Def_PlanksLean_Overlap_Needle

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*}
namespace Annulus
theorem _root_.solution (P : ι → Plank) (A : Finset ι) (k : ι) (x : Plane) :
    ((k ∈ A → inner ℝ x (P k).n < (P k).a) ∧ (k ∉ A → (P k).b < inner ℝ x (P k).n)) ↔
      inner ℝ x (outN P A k) < outC P A k := by
  unfold outN outC
  by_cases hk : k ∈ A
  · simp [hk]
  · simp [hk, inner_neg_right]
end Annulus
