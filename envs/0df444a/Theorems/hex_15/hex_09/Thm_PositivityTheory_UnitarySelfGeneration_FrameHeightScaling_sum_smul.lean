-- Prove2me | Theorems.hex_15.hex_09.Thm_PositivityTheory_UnitarySelfGeneration_FrameHeightScaling_sum_smul
-- name    : PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.sum_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:08:23.567286+00:00
-- url     : https://prove2.me/theorems/15095e63-4db3-565b-9f63-b22fca10c6d8
-- title:
--   Frame Height Scaling: sum smul
-- statement:
--   The Frame Height Scaling construction uses the sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfA.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfA.lean#L77-L79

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

theorem PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.sum_smul {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (c : ℂ) (v : Fin m → ℂ) :
    ∑ a, ‖∑ k, (c • M) k a * v k‖ ^ 2 = ‖c‖ ^ 2 * ∑ a, ‖∑ k, M k a * v k‖ ^ 2 := by sorry
