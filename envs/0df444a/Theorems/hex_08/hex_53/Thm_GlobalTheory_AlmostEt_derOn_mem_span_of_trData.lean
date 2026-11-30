-- Prove2me | Theorems.hex_08.hex_53.Thm_GlobalTheory_AlmostEt_derOn_mem_span_of_trData
-- name    : GlobalTheory.AlmostEt.derOn_mem_span_of_trData
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:52:48.649773+00:00
-- url     : https://prove2.me/theorems/0853ea53-4e80-4698-86b8-c8ebe43410cd
-- title:
--   Almost Et: der On mem span of tr Data
-- statement:
--   The Almost Et construction uses the der On mem span of tr Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlmostDualTraceDerivationMemSpanValues.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlmostDualTraceDerivationMemSpanValues.lean#L8-L23

import Mathlib
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_87.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnVanishingOnSubalgebraKilledSqStatement
import Definitions.hex_20.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlmostDualTraceDerivationMemSpanValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open GlobalTheory GlobalTheory.AlmostEt

theorem GlobalTheory.AlmostEt.derOn_mem_span_of_trData : ∀ (A S M : Type) [CommRing A] [CommRing S] [Algebra A S]
    [AddCommGroup M] [Module S M] (B C : Subalgebra A S) (tr : S → S) (n : ℕ) (a b : Fin n → S) (e : S),
    IsTrData B C tr a b e → ∀ D : S → M, IsDerOn C D → ∀ x ∈ C,
      (e * e) • D x ∈ Submodule.span S (D '' (B : Set S)) := by sorry
