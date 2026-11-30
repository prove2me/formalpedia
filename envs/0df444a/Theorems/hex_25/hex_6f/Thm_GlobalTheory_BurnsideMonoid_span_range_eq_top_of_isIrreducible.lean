-- Prove2me | Theorems.hex_25.hex_6f.Thm_GlobalTheory_BurnsideMonoid_span_range_eq_top_of_isIrreducible
-- name    : GlobalTheory.BurnsideMonoid.span_range_eq_top_of_isIrreducible
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:41:15.408252+00:00
-- url     : https://prove2.me/theorems/256f4bf6-6557-5480-a41e-7e89509d292d
-- title:
--   Burnside Monoid: span range eq top of is Irreducible
-- statement:
--   The Burnside Monoid construction uses the span range eq top of is Irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanEqTopOfIrreducibleOverAlgClosed.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanEqTopOfIrreducibleOverAlgClosed.lean#L8-L38

import Mathlib
import Definitions.hex_2b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanEqTopOfIrreducibleOverAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix
open GlobalTheory GlobalTheory.BurnsideMonoid
open scoped MonoidAlgebra

theorem GlobalTheory.BurnsideMonoid.span_range_eq_top_of_isIrreducible {G K V : Type} [Monoid G] [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (τ : Representation K G V)
    (h : τ.IsIrreducible) : Submodule.span K (Set.range τ) = ⊤ := by sorry
