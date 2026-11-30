-- Prove2me | Theorems.hex_08.hex_eb.Thm_GlobalTheory_CompanionTheory_PresSobA_one_mem_GLs
-- name    : GlobalTheory.CompanionTheory.PresSobA.one_mem_GLs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:08:14.709663+00:00
-- url     : https://prove2.me/theorems/08eb7f63-8711-5f96-bcbc-99c735a1b1cd
-- title:
--   Pres Sob A: one mem GLs
-- statement:
--   The Pres Sob A construction uses the one mem GLs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ApproximateIdentityExists.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ApproximateIdentityExists.lean#L12-L13

import Mathlib
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_7f.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ApproximateIdentityExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.PresSobA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresSobA

theorem GlobalTheory.CompanionTheory.PresSobA.one_mem_GLs (n : ℕ) : (1 : Mat n) ∈ GLs n := by sorry
