-- Prove2me | Theorems.hex_2b.hex_10.Thm_UpperTheory_ConvolutionTheory_Rs_eq_exp
-- name    : UpperTheory.ConvolutionTheory.Rs.eq_exp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:03:47.35002+00:00
-- url     : https://prove2.me/theorems/2b108967-df65-529f-8e17-a6f871967189
-- title:
--   Rs: eq exp
-- statement:
--   The Rs construction uses the eq exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AnalyticSeries/AnalyticAtTsum.lean#L36-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AnalyticSeries/AnalyticAtTsum.lean#L36-L49

import Definitions.hex_6b.hex_d0.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_AbsRigClosed
import Definitions.hex_22.hex_70.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AnalyticSeries_AnalyticAtTsum
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.Rs
open PositivityTheory.RgJS

theorem UpperTheory.ConvolutionTheory.Rs.eq_exp {W X : Type} {q : W → ℕ} {d : X → ℕ} {A : ∀ x, W → Fin (d x) → ℂ} (hS : Sys q X d A) (x y : X)
    (F c : ℂ → ℂ) (σ₀ : ℝ) (hF : ∀ σ : ℝ, 0 < σ → AnalyticAt ℂ F σ) (hc : ∀ σ : ℝ, AnalyticAt ℂ c σ)
    (he : ∀ σ : ℝ, σ₀ < σ → F σ = c σ * eul q (A x) (A y) σ) (σ : ℝ) (hσ : 1 < σ) :
    F σ = c σ * Complex.exp (∑' p, lterm q (A x) (A y) σ p) := by sorry
