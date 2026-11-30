-- Prove2me | Theorems.hex_0a.hex_b6.Thm_GlobalTheory_T_chern_curvature_hermitian_formula
-- name    : GlobalTheory.T.chern_curvature_hermitian_formula
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:25:21.696578+00:00
-- url     : https://prove2.me/theorems/0ab67947-18e2-4956-bffa-47514b7a8b7f
-- title:
--   T: chern curvature hermitian formula
-- statement:
--   The T construction uses the chern curvature hermitian formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernCurvatureHermitianFormulaStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernCurvatureHermitianFormulaStatement.lean#L7-L8

import Mathlib
import Definitions.hex_df.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCurvatureHermitianFormula
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_b8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCurvatureHermitianFormulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chern_curvature_hermitian_formula : ∀ {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] {K : (ι → ℂ) → Matrix n n ℂ} {z : ι → ℂ}, MContDiffAt 2 K z → (∀ᶠ x in 𝓝 z, (K x).IsHermitian) → IsUnit (K z).det → ∀ (ξ : ι → ℂ) (v : n → ℂ), form (K z) (curv K z ξ ξ *ᵥ v) v = form (K z) (conn K z ξ *ᵥ v) (conn K z ξ *ᵥ v) - GlobalTheory.ddbar (fun x => form (K x) v v) z ξ ξ := by sorry
