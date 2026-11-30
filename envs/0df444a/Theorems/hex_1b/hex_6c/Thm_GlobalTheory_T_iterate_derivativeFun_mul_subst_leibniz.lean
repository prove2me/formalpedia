-- Prove2me | Theorems.hex_1b.hex_6c.Thm_GlobalTheory_T_iterate_derivativeFun_mul_subst_leibniz
-- name    : GlobalTheory.T.iterate_derivativeFun_mul_subst_leibniz
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:24:44.238437+00:00
-- url     : https://prove2.me/theorems/1b6caaf1-09fe-4561-9303-577ac4fcf70e
-- title:
--   T: iterate derivative Fun mul subst leibniz
-- statement:
--   The T construction uses the iterate derivative Fun mul subst leibniz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IterateDerivativeFunMulSubstLeibnizStatement.lean#L5-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IterateDerivativeFunMulSubstLeibnizStatement.lean#L5-L7

import Mathlib
import Definitions.hex_20.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IterateDerivativeFunMulSubstLeibniz
import Definitions.hex_ef.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IterateDerivativeFunMulSubstLeibnizStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.iterate_derivativeFun_mul_subst_leibniz : ∀ (k : Type) [Field k] (a φ ψ : PowerSeries k) (l : ℕ), PowerSeries.constantCoeff a = 0 →
 (((PowerSeries.derivativeFun)^[l] (φ * ψ)).subst a : PowerSeries k) = ∑ p ∈ Finset.range (l + 1), l.choose p • ((((PowerSeries.derivativeFun)^[p] φ).subst a : PowerSeries k) * ((PowerSeries.derivativeFun)^[l - p] ψ).subst a) := by sorry
