-- Prove2me | solution 1 for GlobalTheory.T.smul_mem_of_maximalIdeal_pow_of_locally_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:45:30.611095+00:00
-- url     : https://prove2.me/submissions/1bf999a2-bb6f-422e-8f5b-7ecc115af604

import Mathlib
import Definitions.hex_6a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfMaximalIdealPowOfLocallySurjective
import Mathlib
import Definitions.hex_9b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfMaximalIdealPowOfLocallySurjectiveStatement
import Theorems.hex_93.hex_95.Thm_GlobalTheory_smul_mem_of_maximalIdeal_pow_of_locally_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R B : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [AddCommGroup B] [Module R B] [Module.Finite R B] (N : Submodule R B), (∀ (p : Ideal R), p.IsPrime → p ≠ maximalIdeal R → ∀ b : B, ∃ t ∉ p, t • b ∈ N) → ∃ k : ℕ, ∀ x ∈ maximalIdeal R ^ k, ∀ b : B, x • b ∈ N := by
  first | exact @GlobalTheory.smul_mem_of_maximalIdeal_pow_of_locally_eq | exact GlobalTheory.smul_mem_of_maximalIdeal_pow_of_locally_eq | (intros; apply GlobalTheory.smul_mem_of_maximalIdeal_pow_of_locally_eq <;> assumption)
end _root_.GlobalTheory.T
