-- Prove2me | Theorems.hex_39.hex_db.Thm_P2M_GlobalTheory_T_span_eq_top_of_stable_of_isFractionRing__d22b6a219a61
-- name    : P2M_GlobalTheory_T_span_eq_top_of_stable_of_isFractionRing__d22b6a219a61
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:56:17.026167+00:00
-- url     : https://prove2.me/theorems/39db971f-eaef-522d-883b-96379223187a
-- title:
--   P2 M Global Theory T span eq top of stable of is Fraction Ring  d22b6a219a61: P2 M Global Theory T span eq top of stable of is Fraction Ring  d22b6a219a61
-- statement:
--   The P2 M Global Theory T span eq top of stable of is Fraction Ring  d22b6a219a61 construction uses the P2 M Global Theory T span eq top of stable of is Fraction Ring  d22b6a219a61 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfStableOfIsFractionRingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfStableOfIsFractionRingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfStableOfIsFractionRing
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_07.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfStableOfIsFractionRingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_span_eq_top_of_stable_of_isFractionRing__d22b6a219a61 : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k K] [Algebra F K] [FiniteDimensional F K] (B : Subalgebra k K) [IsFractionRing B K] (W : Type) [AddCommGroup W] [Module K W] [Module F W] [IsScalarTower F K W] (S : Set W), (∀ c ∈ B, ∀ w ∈ S, (c : K) • w ∈ S) → Submodule.span K S = ⊤ → Submodule.span F S = ⊤ := by sorry

alias «GlobalTheory».«T».«span_eq_top_of_stable_of_isFractionRing'» := P2M_GlobalTheory_T_span_eq_top_of_stable_of_isFractionRing__d22b6a219a61
