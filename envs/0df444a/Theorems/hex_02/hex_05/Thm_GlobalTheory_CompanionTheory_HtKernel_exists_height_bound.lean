-- Prove2me | Theorems.hex_02.hex_05.Thm_GlobalTheory_CompanionTheory_HtKernel_exists_height_bound
-- name    : GlobalTheory.CompanionTheory.HtKernel.exists_height_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:08:01.896932+00:00
-- url     : https://prove2.me/theorems/02055b84-26cf-5481-9651-f5fedc1f7de7
-- title:
--   Ht Kernel: exists height bound
-- statement:
--   The Ht Kernel construction uses the exists height bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L308-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L308-L313

import Mathlib
import Definitions.hex_51.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_SelmerRankBoundLaurent
import Definitions.hex_5b.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIntegralGLOfLocHeightLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtKernel

theorem GlobalTheory.CompanionTheory.HtKernel.exists_height_bound (K : Type) [Field K] [NumberField K] (n : ℕ) (f : CC K n) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ g : G1 K n, f g ≠ 0 → AutomorphicForm.height (g : AdelicGLn.AdelicGL K n) ≤ Y := by sorry
