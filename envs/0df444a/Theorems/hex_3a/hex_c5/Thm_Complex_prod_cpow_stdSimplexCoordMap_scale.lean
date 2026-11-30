-- Prove2me | Theorems.hex_3a.hex_c5.Thm_Complex_prod_cpow_stdSimplexCoordMap_scale
-- name    : Complex.prod_cpow_stdSimplexCoordMap_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:04:02.132323+00:00
-- url     : https://prove2.me/theorems/3ac5e00d-15c4-54d1-b255-68e4e4319870
-- title:
--   Complex: prod cpow std Simplex Coord Map scale
-- statement:
--   A simplex slice separates a complex Dirichlet monomial into its distinguished-coordinate,
--   radial, and lower-dimensional factors.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Integral/Complex.lean#L169-L205
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Integral/Complex.lean#L169-L205

module
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
public import Definitions.hex_c4.hex_50.Def_Dirichlet_Beta_Complex
public import Definitions.hex_62.hex_34.Def_Dirichlet_Integral_Complex
set_option autoImplicit true
@[expose] public section
open Complex Fintype Filter MeasureTheory MeasureTheory.Measure
open scoped Topology Classical
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]

theorem Complex.prod_cpow_stdSimplexCoordMap_scale
    (i : ι) (b : ι → ℂ) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    {v : {j : ι // j ≠ i} → ℝ} (hv : v ∈ Convexity.StdSimplex.coordinateSet ℝ {j : ι // j ≠ i}) :
    (∏ j, ((stdSimplexCoordMap i (fun q ↦ (1 - t) * v q) j : ℝ) : ℂ) ^ (b j - 1)) =
      (t : ℂ) ^ (b i - 1) *
        (1 - t : ℂ) ^ (∑ q : {j : ι // j ≠ i}, (b q - 1)) *
          ∏ q : {j : ι // j ≠ i}, (v q : ℂ) ^ (b q - 1) := by sorry
