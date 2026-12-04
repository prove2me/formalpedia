-- Prove2me | Theorems.hex_2d.hex_1b.Thm_PositivityTheory_UnitarySelfGeneration_FrameHeightScaling_archSize_smul_sq
-- name    : PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.archSize_smul_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:02:37.72887+00:00
-- url     : https://prove2.me/theorems/2d1b2a9a-f14e-54ba-8230-8be0d2fc8ad5
-- title:
--   Frame Height Scaling: arch Size smul sq
-- statement:
--   The Frame Height Scaling construction uses the arch Size smul sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfA.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfA.lean#L81-L83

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

theorem PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.archSize_smul_sq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) (x : Fin N → ℂ) :
    GlobalTheory.Adelic.archSize (c • A) x ^ 2 = ‖c‖ ^ 2 * GlobalTheory.Adelic.archSize A x ^ 2 := by sorry
