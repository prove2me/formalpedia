-- Prove2me | solution 1 for ALCS.norm_shiftLeft_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:03.576536+00:00
-- url     : https://prove2.me/submissions/7136d200-3556-4aa2-aee6-e9ef6142bf37

module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
public import Theorems.hex_6c.hex_5e.Thm_ALCS_eLpNorm_zeroExt_comp_le
public import Theorems.hex_3d.hex_72.Thm_ALCS_norm_toLp_le_of_eLpNorm_le

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {U : Type*}
open ALCS
variable [NormedAddCommGroup U]
variable {p : ℝ≥0∞}
namespace ALCS
theorem _root_.solution (a : ℝ) (u : Lp U p muPlus) : ‖shiftLeft a u‖ ≤ ‖u‖ :=
  norm_toLp_le_of_eLpNorm_le _ u
    (eLpNorm_zeroExt_comp_le u (measurePreserving_add_left volume a))
end ALCS
