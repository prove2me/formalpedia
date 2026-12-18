-- Prove2me | Theorems.hex_39.hex_7b.Thm_GlobalTheory_T_teichmuller_extension_of_scalars
-- name    : GlobalTheory.T.teichmuller_extension_of_scalars
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:23:59.400777+00:00
-- url     : https://prove2.me/theorems/397b11b9-e690-5a9e-80df-4ad0ebdde964
-- title:
--   T: teichmuller extension of scalars
-- statement:
--   The T construction uses the teichmuller extension of scalars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TeichmullerExtensionOfScalarsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TeichmullerExtensionOfScalarsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TeichmullerExtensionOfScalars
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TeichmullerExtensionOfScalarsStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RingChain
open scoped TensorProduct Pointwise ChangeOfRings
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.teichmuller_extension_of_scalars : ∀ (p k : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (g : R) (u : Rˣ) (s : R →+* R ⧸ Ideal.span {g}), (p : R) ∣ g ^ p ^ k → (∀ r : R, ∃ x : R, s r = Ideal.Quotient.mk _ x ∧ x ^ p ^ k - r ∈ Ideal.span {(p : R)}) → ∀ (P M : Type) [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] (lam : P →+ M) (e : (ModuleCat.extendScalars s).obj (ModuleCat.of R P) ≃+ M), (∀ (r : R) (y : P), e ((Ideal.Quotient.mk _ r : R ⧸ Ideal.span {g}) ⊗ₜ[R, s] y) = r • lam y) → ∃ κ : M →+ P ⧸ (p : R) • (⊤ : Submodule R P), (∀ y, κ (lam y) = Submodule.Quotient.mk ((u : R) • y)) ∧ IsFrobLin R p (p ^ k) κ := by sorry
