-- Prove2me | Theorems.hex_20.hex_90.Thm_GlobalTheory_IsoTriv_GaugeBiadd_cc_pt
-- name    : GlobalTheory.IsoTriv.GaugeBiadd.cc_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:25:01.722205+00:00
-- url     : https://prove2.me/theorems/20901a5b-fc3a-5b1d-85bd-9e7e7c0b306b
-- title:
--   Gauge Biadd: cc pt
-- statement:
--   The Gauge Biadd construction uses the cc pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonGaugeBiadditiveOfLogSumActionLinear.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonGaugeBiadditiveOfLogSumActionLinear.lean#L31-L31

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_05.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonGaugeBiadditiveOfLogSumActionLinear
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_8f.hex_ec.Thm_GlobalTheory_FormalLog_cc_pt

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
open GlobalTheory GlobalTheory.IsoTriv GlobalTheory.IsoTriv.GaugeBiadd
open MvPowerSeries
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.LawLog
open ReciprocityTheory.ChartRestriction.G.TB (dAct)
variable {C : Type} [Field C] {d : ℕ} {σ : Type}

theorem GlobalTheory.IsoTriv.GaugeBiadd.cc_pt {n : ℕ} (j : Fin n) (i : Fin d) : constantCoeff (pt C d j i) = 0 := by sorry
