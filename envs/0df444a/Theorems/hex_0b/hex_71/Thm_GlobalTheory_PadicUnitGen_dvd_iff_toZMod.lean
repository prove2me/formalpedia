-- Prove2me | Theorems.hex_0b.hex_71.Thm_GlobalTheory_PadicUnitGen_dvd_iff_toZMod
-- name    : GlobalTheory.PadicUnitGen.dvd_iff_toZMod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:20:21.885281+00:00
-- url     : https://prove2.me/theorems/0b717b8c-0ebd-42c6-8166-089a744b7e6b
-- title:
--   Padic Unit Gen: dvd iff to ZMod
-- statement:
--   The Padic Unit Gen construction uses the dvd iff to ZMod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRootMulPowApprox.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRootMulPowApprox.lean#L6-L9

import Mathlib
import Definitions.hex_a6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRootMulPowApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
open GlobalTheory GlobalTheory.PadicUnitGen

theorem GlobalTheory.PadicUnitGen.dvd_iff_toZMod {l : ℕ} [Fact l.Prime] (x : ℤ_[l]) :
    (l : ℤ_[l]) ∣ x ↔ PadicInt.toZMod x = 0 := by sorry
