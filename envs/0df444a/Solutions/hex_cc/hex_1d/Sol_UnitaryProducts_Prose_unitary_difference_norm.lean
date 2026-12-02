-- Prove2me | solution 1 for UnitaryProducts.Prose.unitary_difference_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:21:44.534554+00:00
-- url     : https://prove2.me/submissions/66910f43-3345-4ccc-9767-c782acf1903b

module
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps

set_option autoImplicit true
@[expose] public section
public section
open Real Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    (U : unitary A) (V : A) :
    ‖V - (U : A)‖ = ‖star (U : A) * V - 1‖ := by
  have he : star (U : A) * (V - U) = star (U : A) * V - 1 := by
    rw [mul_sub, (Unitary.mem_iff.mp U.property).1]
  rw [← he, CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem U.property)]
end UnitaryProducts.Prose
