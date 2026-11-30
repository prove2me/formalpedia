-- Prove2me | solution 1 for GrothendieckBessel.unitIntervalRealizedCoordinate_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:38:06.454807+00:00
-- url     : https://prove2.me/submissions/f3e663a1-fa29-4703-99ed-906bcf6dadb0

import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
import Mathlib.Probability.Kernel.Representation
import Definitions.hex_d4.hex_a2.Def_Lean_Code_UnitIntervalRealization
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last



set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal unitInterval
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    {J : Type*} [Countable J]
    (g : I → ClosedComplexUnitDiskProduct J) (j : J) (x : I) :
    unitIntervalRealizedCoordinate g j (x : ℝ) =
      ((g x j : ClosedComplexUnitDisk) : ℂ) := by
  simp [unitIntervalRealizedCoordinate]
end GrothendieckBessel
