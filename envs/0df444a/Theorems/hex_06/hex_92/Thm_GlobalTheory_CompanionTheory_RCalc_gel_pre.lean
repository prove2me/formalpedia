-- Prove2me | Theorems.hex_06.hex_92.Thm_GlobalTheory_CompanionTheory_RCalc_gel_pre
-- name    : GlobalTheory.CompanionTheory.RCalc.gel_pre
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:17:28.045038+00:00
-- url     : https://prove2.me/theorems/0692b26b-d952-4ba8-aaf9-3cb9a268bc6e
-- title:
--   RCalc: gel pre
-- statement:
--   The RCalc construction uses the gel pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryMemGLs.lean#L228-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryMemGLs.lean#L228-L236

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

theorem GlobalTheory.CompanionTheory.RCalc.gel_pre (φ : Mat n →L[ℝ] Mat n) (hφ : Set.MapsTo φ (GLs n) (GLs n)) (s : Bool) (m : ℕ)
    (hc : Commute (preE (V := V) φ hφ) (Gl n V s m)) {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) {g : Mat n}
    (hg : g ∈ GLs n) : gel s m (fun y => f (φ y)) g = gel s m f (φ g) := by sorry
