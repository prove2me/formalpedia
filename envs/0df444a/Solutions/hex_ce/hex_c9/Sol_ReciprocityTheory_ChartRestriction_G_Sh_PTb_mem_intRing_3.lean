-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.G.Sh.PTb.mem_intRing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:30:49.358954+00:00
-- url     : https://prove2.me/submissions/d1a6f8e2-cb16-4a8b-9288-c08b1b2cf6f1

import Mathlib
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_51.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_TangentEqLcZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Sh ReciprocityTheory.ChartRestriction.G.Sh.PTb
open MvPowerSeries ReciprocityTheory.PGsh
noncomputable section
variable {C : Type} [Field C]
theorem solution {v : AddValuation C (WithTop ℝ)} {x : C} :
    x ∈ intRing v ↔ IsIntV v x := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold intRing; try unfold IsIntV; first | tauto | simp_all | grind | aesop)
