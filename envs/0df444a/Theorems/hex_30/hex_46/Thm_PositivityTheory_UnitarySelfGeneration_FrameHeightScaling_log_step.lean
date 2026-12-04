-- Prove2me | Theorems.hex_30.hex_46.Thm_PositivityTheory_UnitarySelfGeneration_FrameHeightScaling_log_step
-- name    : PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.log_step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:19:48.574479+00:00
-- url     : https://prove2.me/theorems/3046e2a1-f81d-5617-8eb8-22fae3c97e38
-- title:
--   Frame Height Scaling: log step
-- statement:
--   The Frame Height Scaling construction uses the log step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfA.lean#L85-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfA.lean#L85-L98

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereMeanEqOfFrameNormEq
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField MeasureTheory GlobalTheory.ChowHt GlobalTheory.HeightUnique ReciprocityTheory.MultiplicativeHeights
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.FrameHeightScaling

theorem PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.log_step {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (r : ℝ) {c : ℂ} (hc : c ≠ 0) (v : Fin m → ℂ)
    (h : 0 < ∑ a, ‖∑ k, (((Real.exp r : ℝ) : ℂ) • M) k a * v k‖ ^ 2) :
    Real.log (∑ a, ‖∑ k, M k a * (c * v k)‖ ^ 2) + 2 * r =
      Real.log (∑ a, ‖∑ k, (((Real.exp r : ℝ) : ℂ) • M) k a * v k‖ ^ 2) + Real.log (‖c‖ ^ 2) := by sorry
