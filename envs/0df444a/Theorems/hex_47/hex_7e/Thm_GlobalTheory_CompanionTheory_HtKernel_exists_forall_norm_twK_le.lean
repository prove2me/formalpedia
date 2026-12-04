-- Prove2me | Theorems.hex_47.hex_7e.Thm_GlobalTheory_CompanionTheory_HtKernel_exists_forall_norm_twK_le
-- name    : GlobalTheory.CompanionTheory.HtKernel.exists_forall_norm_twK_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:59:11.84029+00:00
-- url     : https://prove2.me/theorems/477ea9d5-7351-59cd-96d0-392e181ffcb2
-- title:
--   Ht Kernel: exists forall norm tw K le
-- statement:
--   The Ht Kernel construction uses the exists forall norm tw K le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L323-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L323-L342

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

theorem GlobalTheory.CompanionTheory.HtKernel.exists_forall_norm_twK_le (G2h : G2) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    (σ : E ≃ₐ[F] E) (hσ : ∀ τ : E ≃ₐ[F] E, τ ∈ Subgroup.zpowers σ) (n : ℕ) (hn : 0 < n)
    (μ : Measure (G1 E n)) [μ.IsHaarMeasure] (θ : Twist μ) (hθ : IsGalTwist σ θ) (f : CC E n) (hf : Ell σ f) :
    ∃ B : ℝ, ∀ x, ‖twK θ f x‖ ≤ B := by sorry
