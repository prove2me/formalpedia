-- Prove2me | Theorems.hex_43.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_neg_log_norm_le_4d48505522dd
-- name    : P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_neg_log_norm_le_4d48505522dd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:35:57.423955+00:00
-- url     : https://prove2.me/theorems/436dcedf-6208-5eb1-b4ed-b5b29e3d4a7c
-- title:
--   P2 M Ground Theory Heights  Heights Slice Band Abs Energy neg log norm le 4d48505522dd: P2 M Ground Theory Heights  Heights Slice Band Abs Energy neg log norm le 4d48505522dd
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Band Abs Energy neg log norm le 4d48505522dd construction uses the P2 M Ground Theory Heights  Heights Slice Band Abs Energy neg log norm le 4d48505522dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBandAbsEnergy.lean#L69-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBandAbsEnergy.lean#L69-L81

import Mathlib
import Definitions.hex_c8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceTubeBandAbsEnergy
import Definitions.hex_e4.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBandEnergy
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_8f.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBandAbsEnergy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceBandAbsEnergy
variable {n e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_neg_log_norm_le_4d48505522dd {h : HermNorm n} {J : Ideal (MvPolynomial (Fin n) ℂ)} {ℓ x : Fin n → ℂ}
    (hx : x ∈ zeroSet (J ⊔ Ideal.span {linForm ℓ - 1})) :
    -Real.log (h.norm ℓ) ≤ Real.log (h.dualNorm x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceBandAbsEnergy».«neg_log_norm_le» := P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_neg_log_norm_le_4d48505522dd
