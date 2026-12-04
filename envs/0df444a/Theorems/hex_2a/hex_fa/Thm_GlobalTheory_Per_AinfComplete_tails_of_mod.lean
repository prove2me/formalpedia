-- Prove2me | Theorems.hex_2a.hex_fa.Thm_GlobalTheory_Per_AinfComplete_tails_of_mod
-- name    : GlobalTheory.Per.AinfComplete.tails_of_mod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:13:39.450149+00:00
-- url     : https://prove2.me/theorems/2afa9a80-c576-591a-aa32-7a80e6745510
-- title:
--   Ainf Complete: tails of mod
-- statement:
--   The Ainf Complete construction uses the tails of mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NilpotentOfNotIsUnit.lean#L103-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NilpotentOfNotIsUnit.lean#L103-L122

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
variable {A : Type*} [CommRing A]

theorem GlobalTheory.Per.AinfComplete.tails_of_mod (p y : A) [IsAdicComplete (span {p}) A]
    (h : ∀ b : ℕ → A, ∃ t c : ℕ → A, ∀ n, b n = t n - y * t (n + 1) + p * c n) : Tails y := by sorry
