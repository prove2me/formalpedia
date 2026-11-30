-- Prove2me | Theorems.hex_0e.hex_ca.Thm_GlobalTheory_CmIdealGlue_exists_coprime_mul_mem
-- name    : GlobalTheory.CmIdealGlue.exists_coprime_mul_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:53:43.311592+00:00
-- url     : https://prove2.me/theorems/0eca08ef-f3ea-44bf-89c1-2f73435429b2
-- title:
--   Cm Ideal Glue: exists coprime mul mem
-- statement:
--   The Cm Ideal Glue construction uses the exists coprime mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormEquationFromLocalAssociates.lean#L61-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormEquationFromLocalAssociates.lean#L61-L83

import Mathlib
import Definitions.hex_71.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CmIdealGlue
variable {Λ : Type} [CommRing Λ]

theorem GlobalTheory.CmIdealGlue.exists_coprime_mul_mem (J : Ideal Λ) (m : ℕ) (hm : 0 < m) (hmJ : (m : Λ) ∈ J) (x : Λ)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (hx : (Algebra.TensorProduct.includeRight : Λ →ₐ[ℤ] ℤ_[ℓ] ⊗[ℤ] Λ) x ∈
      J.map (Algebra.TensorProduct.includeRight : Λ →ₐ[ℤ] ℤ_[ℓ] ⊗[ℤ] Λ).toRingHom) :
    ∃ n : ℕ, 0 < n ∧ ¬ ℓ ∣ n ∧ (n : Λ) * x ∈ J := by sorry
