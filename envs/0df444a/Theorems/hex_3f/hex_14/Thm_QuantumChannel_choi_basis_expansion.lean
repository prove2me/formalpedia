-- Prove2me | Theorems.hex_3f.hex_14.Thm_QuantumChannel_choi_basis_expansion
-- name    : QuantumChannel.choi_basis_expansion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:39:51.561378+00:00
-- url     : https://prove2.me/theorems/3f1456c7-3166-5dc8-a802-042bc00695c8
-- title:
--   Quantum Channel: choi basis expansion
-- statement:
--   Source: John Watrous, "The Theory of Quantum Information" (Cambridge University Press, 2018), Eq.
--   (2.65). Generalization to an arbitrary algebraic basis, agreeing upon specialization to the standard
--   basis.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L68-L88
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L68-L88

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.choi_basis_expansion
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    choi b Φ =
      ∑ i : ι, ∑ j : ι,
        (endomorphismTensorEquiv (ℋ₁ := ℋ₂) (ℋ₂ := ℋ₁)).symm
          ((Φ (outer_product (b i) (b j))) ⊗ₜ[ℂ] outer_product (b i) (b j)) := by sorry
