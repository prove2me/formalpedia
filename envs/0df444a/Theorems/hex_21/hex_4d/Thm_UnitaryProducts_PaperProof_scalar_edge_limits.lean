-- Prove2me | Theorems.hex_21.hex_4d.Thm_UnitaryProducts_PaperProof_scalar_edge_limits
-- name    : UnitaryProducts.PaperProof.scalar_edge_limits
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:21:27.717766+00:00
-- url     : https://prove2.me/theorems/214dfd83-2e00-5983-9624-d7da408d2fb7
-- title:
--   Paper Proof: scalar edge limits
-- statement:
--   The scalar estimates consumed by the four leading terms of `c₂`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkCoefficients.lean#L38-L73
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkCoefficients.lean#L38-L73

module
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.scalar_edge_limits :
    Tendsto (fun θ ↦ θ * walkLogSlope (2 * π - θ)) (𝓝[>] 0) (𝓝 (2 * π)) ∧
    Tendsto (fun θ ↦ θ * frameBound (2 * π - θ)) (𝓝[>] 0) (𝓝 (1 / (2 * π))) ∧
    Tendsto (fun θ ↦ θ ^ 2 * frameLip (2 * π - θ)) (𝓝[>] 0) (𝓝 (1 / (2 * π))) ∧
    Tendsto (fun θ ↦ θ * uniform_c0 (2 * π - θ)) (𝓝[>] 0) (𝓝 (1 / (2 * π))) ∧
    Tendsto (fun θ ↦ θ * uniform_c1 (2 * π - θ)) (𝓝[>] 0) (𝓝 (1 / (8 * π))) := by sorry
