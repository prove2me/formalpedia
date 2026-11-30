-- Prove2me | Theorems.hex_40.hex_5d.Thm_GlobalTheory_DiscEval_Tends_unique
-- name    : GlobalTheory.DiscEval.Tends.unique
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:53:44.059061+00:00
-- url     : https://prove2.me/theorems/405d3c9e-b7db-4f81-b93b-537c344cd6ae
-- title:
--   Tends: unique
-- statement:
--   The Tends construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueIsEval.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueIsEval.lean#L29-L40

import Mathlib
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open PowerSeries Finset
variable (p : ℕ) {A K C B C' B' : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B] [CommRing C']
  [CommRing B']
variable {p} {i : C →+* B} {i' : C' →+* B'} {κ : K →+* B} {a : A →+* K} {o : A →+* C}

theorem GlobalTheory.DiscEval.Tends.unique [IsHausdorff (Ideal.span {(p : C)}) C] (hi : Function.Injective i) {s : ℕ → B} {y y' : B}
    (h : Tends p i s y) (h' : Tends p i s y') : y = y' := by sorry
