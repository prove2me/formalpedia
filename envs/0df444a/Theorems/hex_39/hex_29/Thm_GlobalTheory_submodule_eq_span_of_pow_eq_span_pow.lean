-- Prove2me | Theorems.hex_39.hex_29.Thm_GlobalTheory_submodule_eq_span_of_pow_eq_span_pow
-- name    : GlobalTheory.submodule_eq_span_of_pow_eq_span_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:03:41.154556+00:00
-- url     : https://prove2.me/theorems/3929f322-e5de-494b-93a2-4f42c54354f3
-- title:
--   Global Theory: submodule eq span of pow eq span pow
-- statement:
--   The Global Theory construction uses the submodule eq span of pow eq span pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SubmoduleEqSpanOfPowEqSpanPow.lean#L16-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SubmoduleEqSpanOfPowEqSpanPow.lean#L16-L38

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_64.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubmoduleEqSpanOfPowEqSpanPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped nonZeroDivisors
open GlobalTheory

theorem GlobalTheory.submodule_eq_span_of_pow_eq_span_pow :
    ∀ (K : Type) [Field K] [NumberField K] (I : Submodule (𝓞 K) K) (β : K) (h : ℕ),
      0 < h → β ≠ 0 → I.FG → I ^ h = Submodule.span (𝓞 K) {β ^ h} →
      I = Submodule.span (𝓞 K) {β} := by sorry
