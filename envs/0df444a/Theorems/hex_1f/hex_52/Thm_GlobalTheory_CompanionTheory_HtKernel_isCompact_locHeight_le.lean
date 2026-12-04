-- Prove2me | Theorems.hex_1f.hex_52.Thm_GlobalTheory_CompanionTheory_HtKernel_isCompact_locHeight_le
-- name    : GlobalTheory.CompanionTheory.HtKernel.isCompact_locHeight_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:56:57.553639+00:00
-- url     : https://prove2.me/theorems/1f52235d-2868-5d23-b01b-c4a723352b9c
-- title:
--   Ht Kernel: is Compact loc Height le
-- statement:
--   The Ht Kernel construction uses the is Compact loc Height le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L104-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L104-L117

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
open AutomorphicForm
variable {E : Type*} [NormedField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.HtKernel.isCompact_locHeight_le [ProperSpace E] (Y : ℝ) :
    IsCompact {h : GL (Fin n) E | locHeight h ≤ Y} := by sorry
