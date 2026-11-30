-- Prove2me | Theorems.hex_07.hex_28.Thm_GlobalTheory_exists_mul_pow_eq_zero_of_forall_isMaximal
-- name    : GlobalTheory.exists_mul_pow_eq_zero_of_forall_isMaximal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:26:09.391472+00:00
-- url     : https://prove2.me/theorems/072860c9-b209-4176-b2be-cfaf8f6c82a9
-- title:
--   Global Theory: exists mul pow eq zero of forall is Maximal
-- statement:
--   The Global Theory construction uses the exists mul pow eq zero of forall is Maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicEqOneOfForallPrimeMaximal.lean#L9-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicEqOneOfForallPrimeMaximal.lean#L9-L31

import Mathlib
import Definitions.hex_22.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicEqOneOfForallPrimeMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PrimeSpectrum
open GlobalTheory
variable {R : Type} [CommRing R]

theorem GlobalTheory.exists_mul_pow_eq_zero_of_forall_isMaximal
    (hR : ∀ P : Ideal R, P.IsPrime → P.IsMaximal) {p : Ideal R} [hp : p.IsPrime] {a : R}
    (ha : a ∈ p) : ∃ t ∉ p, ∃ n : ℕ, t * a ^ n = 0 := by sorry
