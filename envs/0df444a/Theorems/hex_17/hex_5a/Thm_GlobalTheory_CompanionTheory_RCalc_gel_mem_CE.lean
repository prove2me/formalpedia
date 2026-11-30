-- Prove2me | Theorems.hex_17.hex_5a.Thm_GlobalTheory_CompanionTheory_RCalc_gel_mem_CE
-- name    : GlobalTheory.CompanionTheory.RCalc.gel_mem_CE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:10:45.564143+00:00
-- url     : https://prove2.me/theorems/175a3717-99e8-5e11-b7d8-8358b16496b8
-- title:
--   RCalc: gel mem CE
-- statement:
--   The RCalc construction uses the gel mem CE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryMemGLs.lean#L296-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryMemGLs.lean#L296-L305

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

theorem GlobalTheory.CompanionTheory.RCalc.gel_mem_CE (E : KMod n) {f : Mat n → E.V} (hf : f ∈ CE E) (s : Bool) (m : ℕ) : gel s m f ∈ CE E := by sorry
