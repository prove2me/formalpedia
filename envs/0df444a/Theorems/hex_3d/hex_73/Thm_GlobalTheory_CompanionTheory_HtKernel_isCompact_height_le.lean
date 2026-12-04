-- Prove2me | Theorems.hex_3d.hex_73.Thm_GlobalTheory_CompanionTheory_HtKernel_isCompact_height_le
-- name    : GlobalTheory.CompanionTheory.HtKernel.isCompact_height_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:56:57.147637+00:00
-- url     : https://prove2.me/theorems/3d73dd9a-a5a0-5880-b3df-c1c7fba2430a
-- title:
--   Ht Kernel: is Compact height le
-- statement:
--   The Ht Kernel construction uses the is Compact height le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L279-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L279-L290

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
variable (K : Type) [Field K] [NumberField K] (n : ℕ)
attribute [local instance] properSpace_adic

theorem GlobalTheory.CompanionTheory.HtKernel.isCompact_height_le (Y : ℝ) : IsCompact {g : AdelicGLn.AdelicGL K n | AutomorphicForm.height g ≤ Y} := by sorry
