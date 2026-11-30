-- Prove2me | Theorems.hex_21.hex_a6.Thm_UpperTheory_Esk_UnipotentTruncatedIntegral_pt_eta
-- name    : UpperTheory.Esk.UnipotentTruncatedIntegral.pt_eta
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:07:09.643273+00:00
-- url     : https://prove2.me/theorems/21a6ab3d-3f53-4019-9146-780c209c9ddf
-- title:
--   Unipotent Truncated Integral: pt eta
-- statement:
--   The Unipotent Truncated Integral construction uses the pt eta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTruncatedIntegral.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTruncatedIntegral.lean#L16-L20

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_58.hex_1a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTruncatedIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UnipotentTruncatedIntegral
open UpperTheory.Esk

theorem UpperTheory.Esk.UnipotentTruncatedIntegral.pt_eta (z : P) : pt (z.1.re / z.1.im) z.1.im z.2 = z := by sorry
