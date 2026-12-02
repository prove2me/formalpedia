-- Prove2me | Theorems.hex_0b.hex_07.Thm_UnitaryProducts_PaperProof_walk_coefficient_limits
-- name    : UnitaryProducts.PaperProof.walk_coefficient_limits
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:25:11.254349+00:00
-- url     : https://prove2.me/theorems/0b078355-7448-54c4-b753-7be722b72830
-- title:
--   Paper Proof: walk coefficient limits
-- statement:
--   Appendix B: the two inverse-square coefficients and inverse-cube coefficient.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkCoefficients.lean#L109-L131
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkCoefficients.lean#L109-L131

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

theorem UnitaryProducts.PaperProof.walk_coefficient_limits :
    Tendsto (fun θ ↦ uniform_c0 (2 * π - θ) * walkLogSlope (2 * π - θ) * θ ^ 2)
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun θ ↦ walkUniformSecond (2 * π - θ) * θ ^ 2)
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun θ ↦ walk_square (2 * π - θ) * θ ^ 3)
      (𝓝[>] 0) (𝓝 (8 / π + 5 * π / 2 + 2)) := by sorry
