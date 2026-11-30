-- Prove2me | Theorems.hex_3a.hex_79.Thm_GlobalTheory_CompanionTheory_CfFJ_Fam_slice
-- name    : GlobalTheory.CompanionTheory.CfFJ.Fam.slice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:53:07.252801+00:00
-- url     : https://prove2.me/theorems/3a7940b8-2f40-40e8-b96a-4294c9128552
-- title:
--   Fam: slice
-- statement:
--   The Fam construction uses the slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CircleZero.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CircleZero.lean#L30-L31

import Mathlib
import Definitions.hex_52.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CircleZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CfFJ
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {U : Set ℂ}

theorem GlobalTheory.CompanionTheory.CfFJ.Fam.slice {f : ℂ → X → ℂ} (h : Fam U f) {w : ℂ} (hw : w ∈ U) : Continuous (f w) := by sorry
