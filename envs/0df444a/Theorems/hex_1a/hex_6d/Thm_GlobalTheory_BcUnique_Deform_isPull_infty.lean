-- Prove2me | Theorems.hex_1a.hex_6d.Thm_GlobalTheory_BcUnique_Deform_isPull_infty
-- name    : GlobalTheory.BcUnique.Deform.isPull_infty
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:26:34.936957+00:00
-- url     : https://prove2.me/theorems/1a6d050a-be98-50ba-99e0-b80c6ba81d68
-- title:
--   Deform: is Pull infty
-- statement:
--   The Deform construction uses the is Pull infty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDeformationToSplit.lean#L290-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDeformationToSplit.lean#L290-L307

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_a4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormLeOpNormBlockDiagonal
import Definitions.hex_34.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeformationToSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open ReciprocityTheory.AnForm.M (crd0 crd1 projectiveLineChartAtZero projectiveLineChartAtInfinity)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open scoped ContDiff ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.BcUnique GlobalTheory.BcUnique.Deform
variable {M : Type} [TopologicalSpace M] {n r s : ℕ} {A : HolAtlas M n}

theorem GlobalTheory.BcUnique.Deform.isPull_infty (T : HermSeq A r s) : T.IsPull (family T) (fib OnePoint.infty) := by sorry
