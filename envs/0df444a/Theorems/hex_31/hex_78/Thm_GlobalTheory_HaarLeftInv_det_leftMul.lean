-- Prove2me | Theorems.hex_31.hex_78.Thm_GlobalTheory_HaarLeftInv_det_leftMul
-- name    : GlobalTheory.HaarLeftInv.det_leftMul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:00:41.925973+00:00
-- url     : https://prove2.me/theorems/3178d52a-fe4d-4a0b-bbf1-9be39a81e9df
-- title:
--   Haar Left Inv: det left Mul
-- statement:
--   The Haar Left Inv construction uses the det left Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingMulLeft.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingMulLeft.lean#L31-L36

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_c9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearIndependentSkew
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.HaarLeftInv
variable (E : Type) [Field E] [NumberField E] (j : ℕ)

theorem GlobalTheory.HaarLeftInv.det_leftMul (a : MatInf E j) : LinearMap.det (leftMul E j a) = detNorm E j a ^ j := by sorry
