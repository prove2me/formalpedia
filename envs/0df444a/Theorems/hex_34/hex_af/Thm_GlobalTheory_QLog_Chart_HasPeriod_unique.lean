-- Prove2me | Theorems.hex_34.hex_af.Thm_GlobalTheory_QLog_Chart_HasPeriod_unique
-- name    : GlobalTheory.QLog.Chart.HasPeriod.unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:59:58.204932+00:00
-- url     : https://prove2.me/theorems/34af76f5-a0e4-50ec-925a-518f52972394
-- title:
--   Has Period: unique
-- statement:
--   The Has Period construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EqZeroOfForallPowDvd.lean#L229-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EqZeroOfForallPowDvd.lean#L229-L237

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique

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
open MvPowerSeries TensorProduct
open GlobalTheory GlobalTheory.QLog
open GlobalTheory.Katz GlobalTheory.PDivGroup GlobalTheory.Sandwich
open GlobalTheory.QLog.Chart
variable {p : ℕ} {O B Q : Type} [CommRing O] [CommRing B] [CommRing Q] {G : PDivGroup p O} {d : ℕ}
  (c : _root_.GlobalTheory.QLog.Chart G d)
variable {c}

theorem GlobalTheory.QLog.Chart.HasPeriod.unique [Algebra B Q] {θ : B →+* O} (h : IsFrame p Q θ) {t : G.Tate}
    {f : MvPowerSeries (Fin d) Q} {y y' : B} (h1 : c.HasPeriod θ t f y) (h2 : c.HasPeriod θ t f y') :
    y = y' := by sorry
