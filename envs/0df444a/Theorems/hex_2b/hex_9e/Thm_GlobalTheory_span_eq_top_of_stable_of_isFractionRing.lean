-- Prove2me | Theorems.hex_2b.hex_9e.Thm_GlobalTheory_span_eq_top_of_stable_of_isFractionRing
-- name    : GlobalTheory.span_eq_top_of_stable_of_isFractionRing
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:44.539233+00:00
-- url     : https://prove2.me/theorems/2b9e10a0-c649-50fc-93a1-0521aaaec63f
-- title:
--   Global Theory: span eq top of stable of is Fraction Ring
-- statement:
--   The Global Theory construction uses the span eq top of stable of is Fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfStableOfIsFractionRing.lean#L9-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfStableOfIsFractionRing.lean#L9-L43

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_f4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfStableOfIsFractionRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory
open KaehlerDifferential

theorem GlobalTheory.span_eq_top_of_stable_of_isFractionRing :
    ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k K] [Algebra F K] [FiniteDimensional F K] (B : Subalgebra k K) [IsFractionRing B K] (W : Type) [AddCommGroup W] [Module K W] [Module F W] [IsScalarTower F K W] (S : Set W), (∀ c ∈ B, ∀ w ∈ S, (c : K) • w ∈ S) → Submodule.span K S = ⊤ → Submodule.span F S = ⊤ := by sorry
