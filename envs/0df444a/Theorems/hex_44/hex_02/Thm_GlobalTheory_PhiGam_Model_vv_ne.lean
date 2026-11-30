-- Prove2me | Theorems.hex_44.hex_02.Thm_GlobalTheory_PhiGam_Model_vv_ne
-- name    : GlobalTheory.PhiGam.Model.vv_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:50:57.064518+00:00
-- url     : https://prove2.me/theorems/440243e2-ecab-4d9e-b192-e39fe45704dd
-- title:
--   Model: vv ne
-- statement:
--   The Model construction uses the vv ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L24-L24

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
variable (k : Type) [Field k]

theorem GlobalTheory.PhiGam.Model.vv_ne : vv k ≠ 0 := by sorry
