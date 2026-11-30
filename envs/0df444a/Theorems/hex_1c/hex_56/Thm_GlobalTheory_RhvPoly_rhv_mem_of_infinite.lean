-- Prove2me | Theorems.hex_1c.hex_56.Thm_GlobalTheory_RhvPoly_rhv_mem_of_infinite
-- name    : GlobalTheory.RhvPoly.rhv_mem_of_infinite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:37:19.823559+00:00
-- url     : https://prove2.me/theorems/1c566c23-3fab-5925-b1f8-4fb519e8dc0d
-- title:
--   Rhv Poly: rhv mem of infinite
-- statement:
--   The Rhv Poly construction uses the rhv mem of infinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RightOperatorDualMemOfInfinite.lean#L161-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RightOperatorDualMemOfInfinite.lean#L161-L203

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RightOperatorDualMemOfInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.RhvPoly
open MeasureTheory

theorem GlobalTheory.RhvPoly.rhv_mem_of_infinite : ∀ (P : _root_.Formalism.FourierDecayAlt.M.Par) (A : Type) [Ring A] [StarRing A] [Algebra ℂ A]
    (d : _root_.Formalism.FourierDecayAlt.Q.NFData P A) (K : Submodule ℂ A) (S : Set ℂ), S.Infinite →
    (∀ y ∈ S, _root_.GlobalTheory.HatNF.rhv d y ∈ K) → ∀ y : ℂ, _root_.GlobalTheory.HatNF.rhv d y ∈ K := by sorry
