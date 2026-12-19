-- Prove2me | Theorems.hex_3f.hex_82.Thm_UpperTheory_ConvolutionTheory_BW_Op_tp_monomial
-- name    : UpperTheory.ConvolutionTheory.BW.Op.tp_monomial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:39:22.557097+00:00
-- url     : https://prove2.me/theorems/3f82daa9-629c-5e4d-b2f0-50b9e8aee830
-- title:
--   Op: tp monomial
-- statement:
--   The Op construction uses the tp monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/KillOp.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/KillOp.lean#L22-L24

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_50.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_KillOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField MvPolynomial Filter Topology UpperTheory.ConvolutionTheory PositivityTheory.Rg.Fx
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW UpperTheory.ConvolutionTheory.BW.Op
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (ev : PR K n →+* (H →L[ℂ] H)) (B : H →L[ℂ] H)

theorem UpperTheory.ConvolutionTheory.BW.Op.tp_monomial (α : Ix K n →₀ ℕ) : tp ev B (monomial α 1) = B ^ α.degree * zm ev α := by sorry
