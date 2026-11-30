-- Prove2me | solution 1 for SeveralComplexVariables.update_mem_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:53.841039+00:00
-- url     : https://prove2.me/submissions/e2a0e829-ca05-4225-8374-5b67d1da8db1

module
public import Mathlib.Analysis.Complex.Liouville
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
open Complex Function Metric Set
open scoped Classical
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
namespace SeveralComplexVariables
theorem _root_.solution {z : ι → ℂ} {i : ι} {w : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hw : w ∈ closedBall (z i) r) : update z i w ∈ closedBall z r := by
  rw [mem_closedBall, dist_pi_le_iff hr]
  intro j
  by_cases hji : j = i
  · simpa [hji] using hw
  · simpa [Function.update_of_ne hji] using hr
end SeveralComplexVariables
