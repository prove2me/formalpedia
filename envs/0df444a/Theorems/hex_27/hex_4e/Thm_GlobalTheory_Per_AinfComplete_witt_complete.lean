-- Prove2me | Theorems.hex_27.hex_4e.Thm_GlobalTheory_Per_AinfComplete_witt_complete
-- name    : GlobalTheory.Per.AinfComplete.witt_complete
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:13:41.689157+00:00
-- url     : https://prove2.me/theorems/274eb6b7-6663-5b6f-919c-baabdef93d5a
-- title:
--   Ainf Complete: witt complete
-- statement:
--   The Ainf Complete construction uses the witt complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NilpotentOfNotIsUnit.lean#L259-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NilpotentOfNotIsUnit.lean#L259-L282

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Per Ideal Finset
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.AinfComplete
open WittVector
variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

theorem GlobalTheory.Per.AinfComplete.witt_complete [IsDomain R] (y : WittVector p R) (ht : Tails (constantCoeff y))
    (hh : ∀ x : R, (∀ n, constantCoeff y ^ n ∣ x) → x = 0) :
    IsAdicComplete (span {(p : WittVector p R), y}) (WittVector p R) ∧
      IsAdicComplete (span {y}) (WittVector p R) := by sorry
