-- Prove2me | Theorems.hex_24.hex_e2.Thm_UnitaryProducts_Prose_exists_midpointProductOver_truncation_close
-- name    : UnitaryProducts.Prose.exists_midpointProductOver_truncation_close
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:05:57.704331+00:00
-- url     : https://prove2.me/theorems/24e2a747-ee4e-5741-8473-ff05adbdfdff
-- title:
--   Prose: exists midpoint Product Over truncation close
-- statement:
--   Section 3, opening paragraph: checkpoints and a bit precision approximate the evolution
--   of any regulated Hermitian path to any positive tolerance, including paths with jumps.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L171-L215
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L171-L215

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.exists_midpointProductOver_truncation_close {H U : ℝ → 𝕄} {T ε : ℝ}
    (hT : 0 < T) (hreg : Paper.IsRegulated H 0 1)
    (hH : ∀ x ∈ Icc (0 : ℝ) 1, (H x).IsHermitian)
    (hU : Paper.IsEvolution (fun t ↦ H (t / T)) U 0 T) (hε : 0 < ε) :
    ∃ (k n : ℕ) (s : ℕ → ℝ), (Paper.variationCheckpoints H 1 n).2.1 s ∧
      ‖Paper.midpointProductOver (fun x ↦ truncHerm k (H x)) T n s - U T‖ < ε := by sorry
