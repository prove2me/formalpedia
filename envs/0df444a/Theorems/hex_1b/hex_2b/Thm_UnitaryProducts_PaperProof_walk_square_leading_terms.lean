-- Prove2me | Theorems.hex_1b.hex_2b.Thm_UnitaryProducts_PaperProof_walk_square_leading_terms
-- name    : UnitaryProducts.PaperProof.walk_square_leading_terms
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:17.951236+00:00
-- url     : https://prove2.me/theorems/1b2ba26b-c2cf-5d7d-a3ff-3ed044af228e
-- title:
--   Paper Proof: walk square leading terms
-- statement:
--   The four summands in Appendix B's asymptotic proof contribute respectively
--   `8/π`, `π/2`, `2`, and `2π` after multiplication by the cubed free arc.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkCoefficients.lean#L77-L106
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkCoefficients.lean#L77-L106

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

theorem UnitaryProducts.PaperProof.walk_square_leading_terms :
    Tendsto (fun θ ↦ θ ^ 3 * ((1 / 24 + frameBound (2 * π - θ)) /
      Real.cos ((2 * π - θ) / 4) ^ 2)) (𝓝[>] 0) (𝓝 (8 / π)) ∧
    Tendsto (fun θ ↦ θ ^ 3 * (uniform_c1 (2 * π - θ) *
      walkLogSlope (2 * π - θ) ^ 2)) (𝓝[>] 0) (𝓝 (π / 2)) ∧
    Tendsto (fun θ ↦ θ ^ 3 * (2 * frameLip (2 * π - θ) *
      walkLogSlope (2 * π - θ))) (𝓝[>] 0) (𝓝 2) ∧
    Tendsto (fun θ ↦ θ ^ 3 * ((frameBound (2 * π - θ) - frameBound 0) *
      walkLogSlope (2 * π - θ) ^ 2)) (𝓝[>] 0) (𝓝 (2 * π)) := by sorry
