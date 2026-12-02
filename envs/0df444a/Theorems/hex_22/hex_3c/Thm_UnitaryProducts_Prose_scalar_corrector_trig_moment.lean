-- Prove2me | Theorems.hex_22.hex_3c.Thm_UnitaryProducts_Prose_scalar_corrector_trig_moment
-- name    : UnitaryProducts.Prose.scalar_corrector_trig_moment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:11:00.298131+00:00
-- url     : https://prove2.me/theorems/223c8112-1650-5ad7-81ae-5ba5982d6a90
-- title:
--   Prose: scalar corrector trig moment
-- statement:
--   The evaluated scalar cell moment in Section 4, written with sine and
--   cosine so that the nonzero resonance obstruction is visible.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ExactCorrection.lean#L63-L75
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ExactCorrection.lean#L63-L75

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

theorem UnitaryProducts.Prose.scalar_corrector_trig_moment {x : ℝ} (hx : x ≠ 0) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), (t : ℂ) * Complex.exp (I * x * (t : ℂ))) =
      I * (2 * Complex.sin ((x : ℂ) / 2) / (x : ℂ) ^ 2 -
        Complex.cos ((x : ℂ) / 2) / x) := by sorry
