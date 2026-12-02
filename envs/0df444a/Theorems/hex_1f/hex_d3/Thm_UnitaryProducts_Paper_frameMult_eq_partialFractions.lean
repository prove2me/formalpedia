-- Prove2me | Theorems.hex_1f.hex_d3.Thm_UnitaryProducts_Paper_frameMult_eq_partialFractions
-- name    : UnitaryProducts.Paper.frameMult_eq_partialFractions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:17:38.056592+00:00
-- url     : https://prove2.me/theorems/1fd3f261-c0fb-500a-a0b7-31a86c8cc044
-- title:
--   Paper: frame Mult eq partial Fractions
-- statement:
--   The partial-fraction series of $\mathcal N$, the scalar series used by the walk comparison,
--   used by `frameBound_abs_eq_frameMult`: off
--   $2\pi\mathbb Z\setminus\{0\}$, the series
--   $\sum_{n\ge1}2/(4\pi^2n^2-x^2)$ equals `frameMult x`, the cotangent form by which the paper
--   defines $\mathcal N$ (eq:N-def, §4.1).
--
--   Reading the statement against the paper:
--   * For $x\ne0$, `frameMult x` is $(1-(x/2)\cot(x/2))/x^2$, so the equation is the paper's
--     identity divided by $x^2$.
--   * The right side is the series, summed over `ℕ+`.
--   * The hypothesis excludes only $2\pi\mathbb Z\setminus\{0\}$, where $\mathcal N$ is undefined. At
--     $x=0$, where `frameMult 0 = 1/12`, the statement is $\mathcal N(0)=1/12$.
--
--   The proof follows the paper's: (1) at $x=0$, $\sum_n n^{-2}=\pi^2/6$ (Mathlib's
--   `hasSum_zeta_two`); (2) otherwise Mathlib's partial fractions of the cotangent, rescaled
--   (`frameMult_eq_tsum`).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicCharacterization.lean#L62-L81
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicCharacterization.lean#L62-L81

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
public import Mathlib.NumberTheory.ZetaValues
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts UnitaryProducts.Paper

theorem UnitaryProducts.Paper.frameMult_eq_partialFractions {x : ℝ}
    (hx : ∀ n : ℤ, n ≠ 0 → x ≠ 2 * π*n) :
    UnitaryProducts.Corrector.frameMult x = ∑' n : ℕ+, 2/(4*π^2*(n:ℝ)^2-x^2) := by sorry
