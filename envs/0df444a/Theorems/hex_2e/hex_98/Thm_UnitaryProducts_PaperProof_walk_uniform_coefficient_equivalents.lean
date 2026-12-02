-- Prove2me | Theorems.hex_2e.hex_98.Thm_UnitaryProducts_PaperProof_walk_uniform_coefficient_equivalents
-- name    : UnitaryProducts.PaperProof.walk_uniform_coefficient_equivalents
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:49.779267+00:00
-- url     : https://prove2.me/theorems/2e981673-9fa9-5f69-a1f6-6e273de3e689
-- title:
--   Paper Proof: walk uniform coefficient equivalents
-- statement:
--   The three asymptotic equivalents for a corrector on every rounded-clock cell.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConstants.lean#L224-L241
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConstants.lean#L224-L241

module
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Prose
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.walk_uniform_coefficient_equivalents :
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun θ ↦ walkJRSFirst (2 * π - θ))
      (fun θ ↦ 2 / θ ^ 2) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun θ ↦ walkUniformSecond (2 * π - θ))
      (fun θ ↦ 1 / θ ^ 2) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun θ ↦ walkUniformSquare (2 * π - θ))
      (fun θ ↦ (4 + π / 2) / θ ^ 3) := by sorry
