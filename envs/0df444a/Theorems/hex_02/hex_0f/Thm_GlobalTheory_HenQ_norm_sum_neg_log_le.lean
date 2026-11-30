-- Prove2me | Theorems.hex_02.hex_0f.Thm_GlobalTheory_HenQ_norm_sum_neg_log_le
-- name    : GlobalTheory.HenQ.norm_sum_neg_log_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:28:54.606303+00:00
-- url     : https://prove2.me/theorems/020f2499-f610-524a-9dc6-8bd7f9b48ace
-- title:
--   Hen Q: norm sum neg log le
-- statement:
--   The Hen Q construction uses the norm sum neg log le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerLLocPolyNeZeroFarRight.lean#L30-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerLLocPolyNeZeroFarRight.lean#L30-L45

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableAbsNormRpowHeightOneSpectrum
import Definitions.hex_4a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EulerLLocPolyNeZeroFarRight
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Polynomial GroundTheory.Automorphic UpperTheory.V
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin)
open UpperTheory.V.TR (Rinf Lie chart infGL pInf toL rmul invSet CuspSub)
open scoped ContDiff
open GlobalTheory.HenQ
open GlobalTheory GlobalTheory.HenQ

theorem GlobalTheory.HenQ.norm_sum_neg_log_le (x : ℂ) (r : ℝ) (hr : r ≤ 1 / 2) (m : Multiset ℂ) (h : ∀ b ∈ m, ‖b * x‖ ≤ r) :
    ‖(m.map fun b => -Complex.log (1 - b * x)).sum‖ ≤ m.card * (3 / 2 * r) := by sorry
