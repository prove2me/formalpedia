-- Prove2me | Theorems.hex_3d.hex_6a.Thm_GlobalTheory_ConvSer_nMul_coeff_one
-- name    : GlobalTheory.ConvSer.nMul_coeff_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:27:13.248382+00:00
-- url     : https://prove2.me/theorems/3d6a59ec-ea15-4d35-86a5-9a1714291cc1
-- title:
--   Conv Ser: n Mul coeff one
-- statement:
--   The Conv Ser construction uses the n Mul coeff one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormalGroupNatMulSeriesProperties.lean#L84-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormalGroupNatMulSeriesProperties.lean#L84-L91

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_d3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConvSer
open MvPowerSeries Finsupp

theorem GlobalTheory.ConvSer.nMul_coeff_one {R : Type*} [CommRing R] (F : FormalGroup R) (n : ℕ) :
    PowerSeries.coeff 1 (nMul F n) = (n : R) := by sorry
