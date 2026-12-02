-- Prove2me | Theorems.hex_34.hex_d8.Thm_UnitaryProducts_Prose_scalar_corrector_resonant_obstruction
-- name    : UnitaryProducts.Prose.scalar_corrector_resonant_obstruction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:24:34.269966+00:00
-- url     : https://prove2.me/theorems/34d8760e-8573-54d9-8ebc-3ac3decc5bb5
-- title:
--   Prose: scalar corrector resonant obstruction
-- statement:
--   Equal end values at resonance force the integrated forcing to vanish.
--   The proof is the integrating-factor argument in Section 4.1.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ExactCorrection.lean#L132-L163
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ExactCorrection.lean#L132-L163

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.scalar_corrector_resonant_obstruction {m : ℤ} (hm : m ≠ 0)
    (a : ℂ) (y : ℝ → ℂ)
    (hc : ContinuousOn y (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hy : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt y
      ((t : ℂ) * a - I * (2 * π * m : ℝ) * y t) t)
    (hp : y (1 / 2) = y (-1 / 2)) :
    a * (∫ t in (-1 / 2 : ℝ)..(1 / 2),
      (t : ℂ) * Complex.exp (I * (2 * π * m : ℝ) * (t : ℂ))) =
      -I * (-1 : ℂ)^m * a / (2 * π * m : ℝ) ∧
    -I * (-1 : ℂ)^m * a / (2 * π * m : ℝ) = 0 := by sorry
