-- Prove2me | solution 1 for QuantumChannel.cp_of_choiPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:53:49.316521+00:00
-- url     : https://prove2.me/submissions/e956201c-273b-408c-a1c3-c0dc1cf31b9b

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_a3.hex_27.Thm_QuantumChannel_hasStinespring_of_hasRankStinespring
import Theorems.hex_9a.hex_b4.Thm_QuantumChannel_hasRankKraus_of_choiPositive
import Theorems.hex_e9.hex_a9.Thm_QuantumChannel_hasRankStinespring_of_hasRankKraus
import Theorems.hex_cf.hex_d1.Thm_QuantumChannel_cp_of_hasStinespring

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
    ChoiPositive b Φ → IsCompletelyPositive Φ :=
  cp_of_hasStinespring Φ ∘
    hasStinespring_of_hasRankStinespring b Φ ∘
    hasRankStinespring_of_hasRankKraus b Φ ∘
    hasRankKraus_of_choiPositive b Φ
end QuantumChannel
