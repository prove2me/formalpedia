-- Prove2me | Theorems.hex_09.hex_8d.Thm_GlobalTheory_RealMult_SpanDual_dualLat_le
-- name    : GlobalTheory.RealMult.SpanDual.dualLat_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:40:34.117111+00:00
-- url     : https://prove2.me/theorems/098dcdcd-c11e-5785-bd57-61e59de06ca9
-- title:
--   Span Dual: dual Lat le
-- statement:
--   The Span Dual construction uses the dual Lat le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeRealMultiplicationSpan.lean#L66-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeRealMultiplicationSpan.lean#L66-L124

import Mathlib
import Definitions.hex_85.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsHolFormConst_58064b724eb41eb4
import Definitions.hex_6b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRealMultiplicationSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.RealMult
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.SpanDual

theorem GlobalTheory.RealMult.SpanDual.dualLat_le {F : Type} [Field F] [NumberField F] (𝔠 : FracId F) (c : 𝔠.elt) (hc0 : (c : F) ≠ 0)
    (N : Submodule (𝓞 F) F) (hN0 : N ≠ ⊥) (hN : N ≤ dualLat 𝔠)
    (H : ∀ t : F, (∀ y ∈ N, ∃ m : ℤ, Algebra.trace ℚ F ((c : F) * t * y) = m) →
      ∀ a : 𝓞 F, (∀ d : 𝔠.elt, ∃ b : 𝓞 F, a • d = b • c) → IsIntegral ℤ ((a : F) * t)) :
    (dualLat 𝔠 : Submodule (𝓞 F) F) ≤ N := by sorry
