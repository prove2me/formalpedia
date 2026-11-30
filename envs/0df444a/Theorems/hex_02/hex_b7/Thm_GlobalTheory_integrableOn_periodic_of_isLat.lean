-- Prove2me | Theorems.hex_02.hex_b7.Thm_GlobalTheory_integrableOn_periodic_of_isLat
-- name    : GlobalTheory.integrableOn_periodic_of_isLat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:08:38.926332+00:00
-- url     : https://prove2.me/theorems/02b72152-3055-58a4-a8f0-cb0098baf3e1
-- title:
--   Global Theory: integrable On periodic of is Lat
-- statement:
--   The Global Theory construction uses the integrable On periodic of is Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnPeriodicFundamentalDomain.lean#L10-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnPeriodicFundamentalDomain.lean#L10-L41

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_0a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnPeriodicFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
open GlobalTheory

theorem GlobalTheory.integrableOn_periodic_of_isLat {g : ℕ} {V : Type} [NormedAddCommGroup V]
    (M : Submodule ℤ (Fl g)) (hM : IsLat M) (D : Set (Fl g))
    (hD : IsAddFundamentalDomain M D volume) (φ : Fl g → V) (hφ : Continuous φ)
    (hper : ∀ l ∈ M, ∀ x, φ (x + l) = φ x) : IntegrableOn φ D := by sorry
