-- Prove2me | Theorems.hex_14.hex_af.Thm_QuantumChannel_traceOutRight_kraus
-- name    : QuantumChannel.traceOutRight_kraus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:40:29.492162+00:00
-- url     : https://prove2.me/theorems/14af4f48-d652-566a-81fb-12e4d7eba089
-- title:
--   Quantum Channel: trace Out Right kraus
-- statement:
--   Source: John Watrous, "The Theory of Quantum Information" (Cambridge University Press,
--   2018), Proposition 2.20. Partial correspondence to a corollary obtained from the diagonal
--   specialization A=B=V. Uses a standard finite environment and does not assert cross terms between two
--   families, isometry, the TP condition, or minimality.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L183-L192
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L183-L192

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.traceOutRight_kraus
    {κ : Type u} [DecidableEq κ] [Fintype κ]
    (A : κ → (ℋ₁ →ₗ[ℂ] ℋ₂)) (X : L ℋ₁) :
    traceOutRight ((((krausToStinespringOperator (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) A).comp X).comp
      (LinearMap.adjoint (krausToStinespringOperator (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) A)))) =
      ∑ a : κ, (A a).comp (X.comp (LinearMap.adjoint (A a))) := by sorry
