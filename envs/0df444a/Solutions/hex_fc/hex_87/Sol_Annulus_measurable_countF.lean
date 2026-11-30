-- Prove2me | solution 1 for Annulus.measurable_countF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:09.240396+00:00
-- url     : https://prove2.me/submissions/73daf430-737b-4046-b656-730200916c7f

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
public import Theorems.hex_85.hex_8a.Thm_Annulus_countF_eq_sum
public import Theorems.hex_c7.hex_44.Thm_Annulus_Plank_measurableSet_carrier


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) : Measurable (fun x => (countF P x : ℝ≥0∞)) := by
  simp_rw [countF_eq_sum]
  exact Finset.measurable_sum _ (fun i _ => measurable_one.indicator (P i).measurableSet_carrier)
end Annulus
