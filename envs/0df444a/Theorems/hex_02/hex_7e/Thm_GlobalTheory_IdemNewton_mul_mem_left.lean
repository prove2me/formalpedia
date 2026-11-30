-- Prove2me | Theorems.hex_02.hex_7e.Thm_GlobalTheory_IdemNewton_mul_mem_left
-- name    : GlobalTheory.IdemNewton.mul_mem_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:14:41.898956+00:00
-- url     : https://prove2.me/theorems/027e2d23-b5e2-5d83-a17f-c2bc1cc5ce7f
-- title:
--   Idem Newton: mul mem left
-- statement:
--   The Idem Newton construction uses the mul mem left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentLiftAdicCompleteFreeAlgebra.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentLiftAdicCompleteFreeAlgebra.lean#L31-L37

import Mathlib
import Definitions.hex_03.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentLiftAdicCompleteFreeAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
open GlobalTheory GlobalTheory.IdemNewton
variable {A : Type} [CommRing A] {Λ : Type} [Ring Λ] [Algebra A Λ]

theorem GlobalTheory.IdemNewton.mul_mem_left {J : Ideal A} {z : Λ} (y : Λ) (hz : z ∈ J • (⊤ : Submodule A Λ)) :
    y * z ∈ J • (⊤ : Submodule A Λ) := by sorry
