-- Prove2me | Theorems.hex_1d.hex_56.Thm_GlobalTheory_CycFr_Red_lvl_dvd_of_dvd_sq
-- name    : GlobalTheory.CycFr.Red.lvl_dvd_of_dvd_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:44:40.489704+00:00
-- url     : https://prove2.me/theorems/1d560558-afc5-4c40-a090-112af4cd90a1
-- title:
--   Red: lvl dvd of dvd sq
-- statement:
--   The Red construction uses the lvl dvd of dvd sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LvlPolyDistinguished.lean#L79-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LvlPolyDistinguished.lean#L79-L100

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_e5.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LvlPolyDistinguished
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.CycFr
open GlobalTheory GlobalTheory.CycFr GlobalTheory.CycFr.Red
variable {l : ℕ} {R S : Type} [CommRing R] [CommRing S]

theorem GlobalTheory.CycFr.Red.lvl_dvd_of_dvd_sq {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [CharZero O]
    (h : ¬ IsUnit (l : O)) (k : ℕ) (a : O⟦X⟧) (ha : lvl l O k ∣ a ^ 2) : lvl l O k ∣ a := by sorry
