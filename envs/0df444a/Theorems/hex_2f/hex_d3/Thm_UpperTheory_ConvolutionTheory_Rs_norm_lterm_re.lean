-- Prove2me | Theorems.hex_2f.hex_d3.Thm_UpperTheory_ConvolutionTheory_Rs_norm_lterm_re
-- name    : UpperTheory.ConvolutionTheory.Rs.norm_lterm_re
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T19:35:36.393594+00:00
-- url     : https://prove2.me/theorems/2fd34648-7281-5477-a656-a6e885e89304
-- title:
--   Rs: norm lterm re
-- statement:
--   The Rs construction uses the norm lterm re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AnalyticSeries/AnalyticAtTsum.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AnalyticSeries/AnalyticAtTsum.lean#L11-L14

import Definitions.hex_6b.hex_d0.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_AbsRigClosed
import Definitions.hex_22.hex_70.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AnalyticSeries_AnalyticAtTsum
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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

theorem UpperTheory.ConvolutionTheory.Rs.norm_lterm_re {W A B : Type} [Fintype A] [Fintype B] (q : W → ℕ) (hq : ∀ w, 2 ≤ q w) (α : W → A → ℂ) (β : W → B → ℂ)
    (s : ℂ) (p : W × ℕ) : ‖lterm q α β s p‖ = ‖lterm q α β (s.re : ℝ) p‖ := by sorry
