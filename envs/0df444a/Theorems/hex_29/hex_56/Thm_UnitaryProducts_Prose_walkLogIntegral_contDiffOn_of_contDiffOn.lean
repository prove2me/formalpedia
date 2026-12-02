-- Prove2me | Theorems.hex_29.hex_56.Thm_UnitaryProducts_Prose_walkLogIntegral_contDiffOn_of_contDiffOn
-- name    : UnitaryProducts.Prose.walkLogIntegral_contDiffOn_of_contDiffOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:32:21.46916+00:00
-- url     : https://prove2.me/theorems/295636a1-89d4-5c6a-ac62-74ee7f525ebc
-- title:
--   Prose: walk Log Integral cont Diff On of cont Diff On
-- statement:
--   Lemma A.2(ii): the only smoothness hypothesis needed for twice differentiating
--   the resolvent integral is `C²` of the walk; its within-derivatives supply `D` and `E`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkLogLocal.lean#L274-L297
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkLogLocal.lean#L274-L297

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator Pointwise
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.walkLogIntegral_contDiffOn_of_contDiffOn {V : ℝ → 𝕄} {a b : ℝ}
    (hab : a < b) (hc : ContDiffOn ℝ 2 V (Icc a b))
    (hu : ∀ s ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1, IsUnit (1 + u • (V s - 1))) :
    let D := derivWithin V (Icc a b)
    let E := derivWithin D (Icc a b)
    ContDiffOn ℝ 2 (fun s ↦ walkLogIntegral (V s)) (Icc a b) ∧
      ContinuousOn (fun s ↦ walkLogSecondIntegral (V s) (D s) (E s)) (Icc a b) ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt (fun t ↦ walkLogIntegral (V t))
        (walkLogFirstIntegral (V s) (D s)) (Icc a b) s) ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt (fun t ↦ walkLogFirstIntegral (V t) (D t))
        (walkLogSecondIntegral (V s) (D s) (E s)) (Icc a b) s) := by sorry
