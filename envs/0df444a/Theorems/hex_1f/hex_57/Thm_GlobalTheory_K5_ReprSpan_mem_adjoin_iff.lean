-- Prove2me | Theorems.hex_1f.hex_57.Thm_GlobalTheory_K5_ReprSpan_mem_adjoin_iff
-- name    : GlobalTheory.K5.ReprSpan.mem_adjoin_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:45:32.142674+00:00
-- url     : https://prove2.me/theorems/1f57687e-7bd3-556b-9eff-716305ec20db
-- title:
--   Repr Span: mem adjoin iff
-- statement:
--   The Repr Span construction uses the mem adjoin iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMulMemSpanAlgebraicOverPadicIntegers.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMulMemSpanAlgebraicOverPadicIntegers.lean#L30-L36

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_4f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulMemSpanAlgebraicOverPadicIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.ReprSpan
open Polynomial
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.K5.ReprSpan.mem_adjoin_iff (z : Ω) :
    z ∈ Algebra.adjoin (O0 p) {x : Ω | IsAlgZp p x} ↔
      z ∈ Submodule.span (O0 p) {x : Ω | IsAlgZp p x} := by sorry
