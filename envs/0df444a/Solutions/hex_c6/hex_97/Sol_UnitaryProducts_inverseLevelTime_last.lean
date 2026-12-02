-- Prove2me | solution 1 for UnitaryProducts.inverseLevelTime_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:08:53.139164+00:00
-- url     : https://prove2.me/submissions/d0d59f26-ce2a-41c4-9994-01b373c7a900

module
public import Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
attribute [local simp] UnitaryProducts.inverseLevelTime_zero

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (φ : ℝ → ℝ) (T : ℝ) {n : ℕ} (hn : 0 < n) :
    inverseLevelTime φ T n n = T := by simp [inverseLevelTime, hn.ne']
end UnitaryProducts
