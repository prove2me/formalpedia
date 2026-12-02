-- Prove2me | Theorems.hex_2c.hex_7f.Thm_UnitaryProducts_Prose_scalar_corrector_boundary
-- name    : UnitaryProducts.Prose.scalar_corrector_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:15:27.240355+00:00
-- url     : https://prove2.me/theorems/2c7f81b5-d6cf-5549-ac37-d542973c1ca5
-- title:
--   Prose: scalar corrector boundary
-- statement:
--   The scalar entry of the equal-endpoint boundary identity in Section 4.
--   Only a continuously differentiable solution on the cell is needed.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ExactCorrection.lean#L79-L101
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ExactCorrection.lean#L79-L101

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

theorem UnitaryProducts.Prose.scalar_corrector_boundary {x : ℝ} (hx : x ≠ 0) {a : ℂ} {y : ℝ → ℂ}
    (hc : ContinuousOn y (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hy : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt y ((t : ℂ) * a - I * x * y t) t)
    (hend : y (-1 / 2) = y (1 / 2)) :
    2 * I * Complex.sin ((x : ℂ) / 2) * y (1 / 2) =
      I * (2 * Complex.sin ((x : ℂ) / 2) / (x : ℂ) ^ 2 -
        Complex.cos ((x : ℂ) / 2) / x) * a := by sorry
