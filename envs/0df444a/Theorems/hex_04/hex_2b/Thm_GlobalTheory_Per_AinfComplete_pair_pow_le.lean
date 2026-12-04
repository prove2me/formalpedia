-- Prove2me | Theorems.hex_04.hex_2b.Thm_GlobalTheory_Per_AinfComplete_pair_pow_le
-- name    : GlobalTheory.Per.AinfComplete.pair_pow_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:13:39.429788+00:00
-- url     : https://prove2.me/theorems/042bcbb4-9ded-5df9-b031-43f05d6231d6
-- title:
--   Ainf Complete: pair pow le
-- statement:
--   The Ainf Complete construction uses the pair pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NilpotentOfNotIsUnit.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NilpotentOfNotIsUnit.lean#L65-L67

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

theorem GlobalTheory.Per.AinfComplete.pair_pow_le (p y : A) (n : ℕ) : span {p, y} ^ (2 * n) ≤ span {p ^ n, y ^ n} := by sorry
