-- Prove2me | solution 1 for ALCS.exists_bounded_rep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:29.147342+00:00
-- url     : https://prove2.me/submissions/3df362e8-9b07-42cf-a4dc-9fcbb0486653

module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
public import Theorems.hex_02.hex_c0.Thm_ALCS_ae_norm_le

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {U : Type*}
open ALCS
variable [NormedAddCommGroup U]
namespace ALCS
theorem _root_.solution (u : Lp U ∞ muPlus) {C : ℝ}
    (hC : 0 ≤ C) (hu : ‖u‖ ≤ C) :
    ∃ f : ℝ → U, StronglyMeasurable f ∧ (∀ t, ‖f t‖ ≤ C) ∧ ⇑u =ᵐ[muPlus] f := by
  let f : ℝ → U := fun t => if ‖u t‖ ≤ C then u t else 0
  have hf : StronglyMeasurable f :=
    StronglyMeasurable.ite
      ((Lp.stronglyMeasurable u).norm.measurableSet_le stronglyMeasurable_const)
      (Lp.stronglyMeasurable u) stronglyMeasurable_const
  refine ⟨f, hf, ?_, ?_⟩
  · intro t
    by_cases ht : ‖u t‖ ≤ C
    · simp [f, ht]
    · simpa [f, ht] using hC
  · filter_upwards [ae_norm_le u] with t ht
    simp [f, ht.trans hu]
end ALCS
