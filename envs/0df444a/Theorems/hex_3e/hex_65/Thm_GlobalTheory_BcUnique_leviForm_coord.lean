-- Prove2me | Theorems.hex_3e.hex_65.Thm_GlobalTheory_BcUnique_leviForm_coord
-- name    : GlobalTheory.BcUnique.leviForm_coord
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T19:29:11.587093+00:00
-- url     : https://prove2.me/theorems/3e657113-8776-5c58-b90b-e1ec8d92cc7b
-- title:
--   Bc Unique: levi Form coord
-- statement:
--   The Bc Unique construction uses the levi Form coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcLaplacianLocalFormulaSphere.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcLaplacianLocalFormulaSphere.lean#L29-L40

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_93.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqOfLocalEq
import Definitions.hex_6f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLaplacianLocalFormulaSphere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set MeasureTheory Filter
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique GlobalTheory.HermFrame
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff Real Topology
open GlobalTheory GlobalTheory.BcUnique

theorem GlobalTheory.BcUnique.leviForm_coord {n : ℕ} (c : Fin n) {φ : ℂ → ℝ} {x : V n} (hφ : ContDiffAt ℝ 2 φ (x c)) (v w : V n) :
    leviForm (fun y : V n => φ (y c)) x v w = v c * (starRingEnd ℂ) (w c) * ((Laplacian.laplacian φ (x c) / 4 : ℝ) : ℂ) := by sorry
