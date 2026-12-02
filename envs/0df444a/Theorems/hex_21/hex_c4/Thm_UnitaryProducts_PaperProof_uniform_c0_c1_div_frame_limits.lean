-- Prove2me | Theorems.hex_21.hex_c4.Thm_UnitaryProducts_PaperProof_uniform_c0_c1_div_frame_limits
-- name    : UnitaryProducts.PaperProof.uniform_c0_c1_div_frame_limits
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:33.081778+00:00
-- url     : https://prove2.me/theorems/21c4688f-ad5a-5199-b40f-854e8ce25e5a
-- title:
--   Paper Proof: uniform c0 c1 div frame limits
-- statement:
--   The endpoint and residual coefficients have leading ratios 1 and 1/4 to
--   `𝒩(w)`. The first two conclusions give their normalized limits as well.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConstants.lean#L84-L113
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConstants.lean#L84-L113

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

theorem UnitaryProducts.PaperProof.uniform_c0_c1_div_frame_limits :
    let N : ℝ → ℝ := fun x ↦ ∑' n : ℕ+, 2 / (4 * π ^ 2 * (n : ℝ) ^ 2 - x ^ 2)
    let c₀ := fun w ↦ N w - N (w / 2) / 2
    let c₁ := fun w ↦ c₀ w / 4 + 1 / 64
    Tendsto (fun θ ↦ θ * c₀ (2 * π - θ)) (𝓝[>] 0) (𝓝 (1 / (2 * π))) ∧
    Tendsto (fun θ ↦ θ * c₁ (2 * π - θ)) (𝓝[>] 0) (𝓝 (1 / (8 * π))) ∧
    Tendsto (fun θ ↦ c₀ (2 * π - θ) / N (2 * π - θ)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun θ ↦ c₁ (2 * π - θ) / N (2 * π - θ)) (𝓝[>] 0) (𝓝 (1 / 4)) := by sorry
