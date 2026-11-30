-- Prove2me | Theorems.hex_10.hex_ef.Thm_GlobalTheory_norm_conj_le_one_of_bounded_coords
-- name    : GlobalTheory.norm_conj_le_one_of_bounded_coords
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:34:01.23754+00:00
-- url     : https://prove2.me/theorems/10efbcc5-ce65-41af-a0de-c127999c09e5
-- title:
--   Global Theory: norm conj le one of bounded coords
-- statement:
--   The Global Theory construction uses the norm conj le one of bounded coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelWeilOrbitalMeasure.lean#L10-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelWeilOrbitalMeasure.lean#L10-L38

import Mathlib
import Definitions.hex_0c.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilOrbitalMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.norm_conj_le_one_of_bounded_coords :
    ∀ (M : Type) [CommRing M] [Algebra ℚ M] (q : ℕ) [Fact q.Prime] (ι : Type) [Fintype ι]
      (f : M →ₗ[ℚ] (ι → ℚ)), Function.Injective f → ∀ (a : M) (B : ℝ),
      (∀ (k : ℕ) (i : ι), ‖((f (a ^ k) i : ℚ) : ℚ_[q])‖ ≤ B) →
      ∀ τ : M →+* PadicAlgCl q, ‖τ a‖ ≤ 1 := by sorry
