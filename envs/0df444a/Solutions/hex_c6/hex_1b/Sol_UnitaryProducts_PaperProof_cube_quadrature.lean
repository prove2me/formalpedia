-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cube_quadrature
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:09:50.096801+00:00
-- url     : https://prove2.me/submissions/f6c2cbba-c34a-4e46-9524-694e7545e7b0

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Theorems.hex_a3.hex_07.Thm_UnitaryProducts_PaperProof_radius_pos
public import Theorems.hex_3f.hex_28.Thm_UnitaryProducts_PaperProof_radius_endpoints
public import Theorems.hex_7d.hex_80.Thm_UnitaryProducts_PaperProof_cube_antiderivative

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (1 / 2 : ℝ) * (∫ v : ℝ in (-1 : ℝ)..1, 1 / Real.sqrt (radius w v) ^ 3) =
      1 / Real.cos (w / 4) ^ 2 := by
  have hcont : Continuous (fun v : ℝ ↦ 1 / Real.sqrt (radius w v) ^ 3) :=
    continuous_const.div ((Real.continuous_sqrt.comp (by unfold radius; fun_prop)).pow 3)
      (fun v ↦ pow_ne_zero _ (Real.sqrt_pos.mpr (radius_pos hw0 hw v)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ ↦ cube_antiderivative hw0 hw v) (hcont.intervalIntegrable _ _)]
  rw [(radius_endpoints w).1, (radius_endpoints w).2, Real.sqrt_one]
  ring
end UnitaryProducts.PaperProof
