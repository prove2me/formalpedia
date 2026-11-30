-- Prove2me | Theorems.hex_1e.hex_a7.Thm_GlobalTheory_exists_common_nonzero_of_polynomial_on_lines
-- name    : GlobalTheory.exists_common_nonzero_of_polynomial_on_lines
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:20:36.943818+00:00
-- url     : https://prove2.me/theorems/1ea7fbcf-8c8f-4b21-8125-76baaf8e216b
-- title:
--   Global Theory: exists common nonzero of polynomial on lines
-- statement:
--   The Global Theory construction uses the exists common nonzero of polynomial on lines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCommonNonzeroOfPolynomialOnRealLines.lean#L5-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCommonNonzeroOfPolynomialOnRealLines.lean#L5-L41

import Mathlib
import Definitions.hex_1c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonNonzeroOfPolynomialOnRealLines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_common_nonzero_of_polynomial_on_lines (V : Type) [AddCommGroup V] [Module ℝ V]
    (ι : Type) [Finite ι] (f : ι → V → ℂ)
    (hpoly : ∀ i a b, ∃ p : Polynomial ℂ, ∀ s : ℝ, f i (a + s • b) = p.eval (s : ℂ))
    (hne : ∀ i, ∃ v, f i v ≠ 0) : ∃ v, ∀ i, f i v ≠ 0 := by sorry
