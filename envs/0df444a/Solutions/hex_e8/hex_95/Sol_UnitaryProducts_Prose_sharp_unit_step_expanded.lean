-- Prove2me | solution 1 for UnitaryProducts.Prose.sharp_unit_step_expanded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:01:00.033166+00:00
-- url     : https://prove2.me/submissions/8ef4470c-62ae-4bc8-8aac-3079fb4d4ff8

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Theorems.hex_2c.hex_e6.Thm_UnitaryProducts_Paper_UnitStepsProse_trapezoid_square_error
public import Theorems.hex_91.hex_4a.Thm_UnitaryProducts_Prose_sharp_unit_step_exponentials


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Complex Real Set Matrix MeasureTheory
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution {T : ℕ} (hT : 0 < T)
    {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsEvolution (fun t ↦ sharpFamily (t / T)) U 0 T) :
    (unitProduct sharpFamily T).1 =
      evol (Matrix.diagonal ![(1 : ℂ), -1])
        ((T : ℝ) / 3 - 1 / 2 + 1 / (6 * T)) := by
  have ht : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have htrap := (UnitStepsProse.trapezoid_square_error hT).2
  rw [integral_pow] at htrap
  norm_num at htrap
  rw [(sharp_unit_step_exponentials hT hU).1]
  congr 1
  field_simp [ht] at htrap ⊢
  linarith
end UnitaryProducts.Prose
