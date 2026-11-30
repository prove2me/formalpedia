-- Prove2me | Theorems.hex_11.hex_41.Thm_GlobalTheory_ResTr_mirSet_zero_iff
-- name    : GlobalTheory.ResTr.mirSet_zero_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:36:12.33406+00:00
-- url     : https://prove2.me/theorems/1141dba4-5e52-5655-8923-5a6a21a8ba7e
-- title:
--   Res Tr: mir Set zero iff
-- statement:
--   The Res Tr construction uses the mir Set zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetAverageEqHarishChandraRestricti.lean#L83-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceMirabolicDetAverageEqHarishChandraRestricti.lean#L83-L101

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_3f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceMirabolicDetAverageEqHarishChandraRestricti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
open GlobalTheory GlobalTheory.ResTr
variable {g : ℕ} [Fact g.Prime]
open Formalism.MainNotions.ArithmeticCylinders

theorem GlobalTheory.ResTr.mirSet_zero_iff {n : ℕ} (h : Gn g (n + 1)) :
    mirSet (Pi.single 0 1) true h ↔ RowsId (h : Mt g (n + 1)) := by sorry
