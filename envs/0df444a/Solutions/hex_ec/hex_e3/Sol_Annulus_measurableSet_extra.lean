-- Prove2me | solution 1 for Annulus.measurableSet_extra
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:28.762865+00:00
-- url     : https://prove2.me/submissions/4df04767-ea71-48b1-a6e1-939684bc5c77

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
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
theorem _root_.solution (Q : Plank) (w : ℝ) :
    MeasurableSet (enlarged Q w \ Q.carrier) :=
  (measurableSet_le (by fun_prop) (by fun_prop)).diff Q.measurableSet_carrier
end Annulus
