-- Prove2me | Theorems.hex_1c.hex_04.Thm_QuantumChannel_basis_outer_coeff
-- name    : QuantumChannel.basis_outer_coeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:38:42.911476+00:00
-- url     : https://prove2.me/theorems/1c0416ed-f462-5bea-b7b1-6c873ea20ab9
-- title:
--   Quantum Channel: basis outer coeff
-- statement:
--   The Quantum Channel construction uses the basis outer coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Representations.lean#L376-L386
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Representations.lean#L376-L386

import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.basis_outer_coeff
    {E : Type u} [Qudit E] {ι : Type*} [DecidableEq ι] [Fintype ι]
    (b : Module.Basis ι ℂ E) (p q i j : ι) :
    b.coord q ((outer_product (b i) (b j))
      ((InnerProductSpace.toDual ℂ E).symm ((b.coord p).toContinuousLinearMap))) =
        if i = p then if j = q then 1 else 0 else 0 := by sorry
