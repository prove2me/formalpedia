-- Prove2me | Theorems.hex_18.hex_fd.Thm_GlobalTheory_CompanionTheory_RCalc_DA_apply
-- name    : GlobalTheory.CompanionTheory.RCalc.DA_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:08:16.000067+00:00
-- url     : https://prove2.me/theorems/18fd4dba-2af8-5f55-a9ef-173b35f42e7a
-- title:
--   RCalc: DA apply
-- statement:
--   The RCalc construction uses the DA apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryMemGLs.lean#L93-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryMemGLs.lean#L93-L94

import Mathlib
import Definitions.hex_d3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjSingleApply
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.RCalc.DA_apply (X : Mat n) (h : Sm n V) {g : Mat n} (hg : g ∈ GLs n) : (DA n V X h).1 g = Rd X h.1 g := by sorry
