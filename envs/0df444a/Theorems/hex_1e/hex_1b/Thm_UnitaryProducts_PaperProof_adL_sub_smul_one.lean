-- Prove2me | Theorems.hex_1e.hex_1b.Thm_UnitaryProducts_PaperProof_adL_sub_smul_one
-- name    : UnitaryProducts.PaperProof.adL_sub_smul_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:58.562359+00:00
-- url     : https://prove2.me/theorems/1e1b9782-aa70-5fa4-94a2-7263bc4a340f
-- title:
--   Paper Proof: ad L sub smul one
-- statement:
--   Subtracting a scalar multiple of the identity leaves the adjoint map unchanged.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkCutFormula.lean#L39-L42
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkCutFormula.lean#L39-L42

module
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector UnitaryProducts.WalkCut
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1

theorem UnitaryProducts.PaperProof.adL_sub_smul_one (H : 𝕄) (c : ℂ) : adL (H - c • 1) = adL H := by sorry
