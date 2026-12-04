-- Prove2me | Theorems.hex_3e.hex_6b.Thm_GlobalTheory_CompanionTheory_HtKernel_absNorm_le_norm
-- name    : GlobalTheory.CompanionTheory.HtKernel.absNorm_le_norm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:59:07.075405+00:00
-- url     : https://prove2.me/theorems/3e6bc5b7-9037-598d-84ab-1c37013ccb33
-- title:
--   Ht Kernel: abs Norm le norm
-- statement:
--   The Ht Kernel construction uses the abs Norm le norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L189-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L189-L206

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

theorem GlobalTheory.CompanionTheory.HtKernel.absNorm_le_norm {v : HeightOneSpectrum (𝓞 K)} {x : v.adicCompletion K} (hx : 1 < ‖x‖) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ ‖x‖ := by sorry
