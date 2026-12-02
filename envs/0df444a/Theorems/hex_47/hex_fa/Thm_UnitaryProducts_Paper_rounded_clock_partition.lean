-- Prove2me | Theorems.hex_47.hex_fa.Thm_UnitaryProducts_Paper_rounded_clock_partition
-- name    : UnitaryProducts.Paper.rounded_clock_partition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:29:40.392191+00:00
-- url     : https://prove2.me/theorems/47fadedc-1900-57d4-8260-d5d633e2750b
-- title:
--   Paper: rounded clock partition
-- statement:
--   The rounded-clock cells form a partition, and the clock equals $j$ on the
--   $j$th open cell. In normalized time ($T=1$) these are precisely the cells used
--   for $T H(q(Ns)/N)$ in the first line of (2.5) (`eq:rounded`).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L82-L150
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L82-L150

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.rounded_clock_partition (H : ℝ → 𝕄) (T : ℝ) (N : ℕ)
    (hT : 0 < T) (hN : 1 ≤ N) :
    (∀ j, 0 < roundedClockDuration T N j) ∧
    UnitaryProducts.switchTime (roundedClockDuration T N) (N+1) = T ∧
    ∀ j < N+1, ∀ s ∈ Ioo
      (UnitaryProducts.switchTime (roundedClockDuration T N) j)
      (UnitaryProducts.switchTime (roundedClockDuration T N) (j+1)),
      H ((⌊(N : ℝ) * s / T + 1 / 2⌋ : ℝ) / N) = H (j/N) := by sorry
