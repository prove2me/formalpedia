-- Prove2me | solution 1 for QuantumChannel.choiPositive_of_cp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:50:37.988158+00:00
-- url     : https://prove2.me/submissions/4cd1fd68-f18c-426c-b498-56efd6ca8006

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_e7.hex_cb.Thm_QuantumChannel_choiPositive_of_amplificationPositive
import Theorems.hex_c6.hex_ec.Thm_QuantumChannel_amplificationPositive_of_cp

set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
namespace QuantumChannel
theorem _root_.solution
    (b : Module.Basis ι ℂ ℋ₁) (Φ : (L ℋ₁) →ₗ[ℂ] (L ℋ₂)) :
    IsCompletelyPositive Φ → ChoiPositive b Φ :=
  choiPositive_of_amplificationPositive b Φ ∘
    amplificationPositive_of_cp Φ
end QuantumChannel
