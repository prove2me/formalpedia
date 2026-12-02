-- Prove2me | Theorems.hex_33.hex_5e.Thm_UnitaryProducts_Paper_checkpoints_rescale
-- name    : UnitaryProducts.Paper.checkpoints_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:21:26.793423+00:00
-- url     : https://prove2.me/theorems/335e4831-085e-5808-a2a0-a64f8ee4a018
-- title:
--   Paper: checkpoints rescale
-- statement:
--   Supports the auxiliary integrated midpoint estimate: checkpoints $s_j$ on $[0,1]$ scale to
--   checkpoints $Ts_j$ on $[0,T]$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L137-L141
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L137-L141

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal Pointwise
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.Paper.checkpoints_rescale {H : ℝ → 𝕄} {T : ℝ} (hT : 0 < T) {n : ℕ} {s : ℕ → ℝ}
    (hs : (variationCheckpoints H 1 n).2.1 s) (G : ℝ → 𝕄) :
    (variationCheckpoints G T n).2.1 (fun j ↦ T * s j) := by sorry
