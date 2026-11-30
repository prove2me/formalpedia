-- Prove2me | Theorems.hex_37.hex_e5.Thm_GlobalTheory_PhiGam_Model_sh_lat
-- name    : GlobalTheory.PhiGam.Model.sh_lat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:50:11.719092+00:00
-- url     : https://prove2.me/theorems/37e572a6-ccda-516f-a867-10e8eca4c866
-- title:
--   Model: sh lat
-- statement:
--   The Model construction uses the sh lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L113-L116

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Model
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam
variable {k : Type} [Field k]

theorem GlobalTheory.PhiGam.Model.sh_lat (a b : ℤ) : sh a (lat k b) = lat k (a + b) := by sorry
