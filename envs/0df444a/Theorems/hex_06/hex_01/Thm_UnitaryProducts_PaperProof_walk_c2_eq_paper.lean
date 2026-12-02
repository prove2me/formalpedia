-- Prove2me | Theorems.hex_06.hex_01.Thm_UnitaryProducts_PaperProof_walk_c2_eq_paper
-- name    : UnitaryProducts.PaperProof.walk_c2_eq_paper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:40.930284+00:00
-- url     : https://prove2.me/theorems/060187b5-429f-568c-a515-b97c66898db2
-- title:
--   Paper Proof: walk c2 eq paper
-- statement:
--   The coefficient `c₂ = 1/(24cos²(w/4)) + c₁S² + η` of the walk comparison, with the series
--   defining `𝒩` and the sine quotient `S`, including the zero-width case.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConstants.lean#L68-L80
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConstants.lean#L68-L80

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

theorem UnitaryProducts.PaperProof.walk_c2_eq_paper {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    let Nf : ℝ → ℝ := fun x ↦ ∑' n : ℕ+, 2 / (4 * π ^ 2 * (n : ℝ) ^ 2 - x ^ 2)
    let S : ℝ → ℝ := fun x ↦ if x = 0 then 1 else (x / 2) / Real.sin (x / 2)
    walkUniformSquare w = 1 / (24 * Real.cos (w / 4) ^ 2) +
      ((Nf w - Nf (w / 2) / 2) / 4 + 1 / 64) * S w ^ 2 +
      (1 + S w) / (2 * (π ^ 2 - w ^ 2 / 4) * Real.cos (w / 4)) := by sorry
