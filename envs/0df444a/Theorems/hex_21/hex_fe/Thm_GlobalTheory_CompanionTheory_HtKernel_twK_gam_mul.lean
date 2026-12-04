-- Prove2me | Theorems.hex_21.hex_fe.Thm_GlobalTheory_CompanionTheory_HtKernel_twK_gam_mul
-- name    : GlobalTheory.CompanionTheory.HtKernel.twK_gam_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:24:02.181637+00:00
-- url     : https://prove2.me/theorems/21febd6a-cd28-5200-ba0a-2eacdb5ecb6b
-- title:
--   Ht Kernel: tw K gam mul
-- statement:
--   The Ht Kernel construction uses the tw K gam mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L44-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L44-L56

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
variable (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G1 K n)) [μ.IsHaarMeasure]

theorem GlobalTheory.CompanionTheory.HtKernel.twK_gam_mul (θ : Twist μ) (f : CC K n) (δ x : G1 K n) (hδ : δ ∈ Gam K n) :
    twK θ f (δ * x) = twK θ f x := by sorry
