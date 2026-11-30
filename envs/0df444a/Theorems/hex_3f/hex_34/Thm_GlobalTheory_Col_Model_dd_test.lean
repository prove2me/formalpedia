-- Prove2me | Theorems.hex_3f.hex_34.Thm_GlobalTheory_Col_Model_dd_test
-- name    : GlobalTheory.Col.Model.dd_test
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:46:10.215117+00:00
-- url     : https://prove2.me/theorems/3f34fd4b-8f07-499c-946d-04ab5ac51582
-- title:
--   Model: dd test
-- statement:
--   The Model construction uses the dd test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/FrobLiftWittClosure.lean#L468-L474
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/FrobLiftWittClosure.lean#L468-L474

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FrobLiftWittClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Model
open GlobalTheory.Col

theorem GlobalTheory.Col.Model.dd_test {R : Type} [CommRing R] (p : ℕ) (hp : 0 < p) :
    dd (phi (R := R) p hp (1 + X)) = (p : PowerSeries R) * phi (R := R) p hp (dd (1 + X : PowerSeries R)) := by sorry
