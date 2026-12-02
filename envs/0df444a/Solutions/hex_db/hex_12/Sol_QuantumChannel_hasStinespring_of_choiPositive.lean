-- Prove2me | solution 1 for QuantumChannel.hasStinespring_of_choiPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:53:41.746157+00:00
-- url     : https://prove2.me/submissions/9744a694-7306-47d6-9e3d-07592fcf42c9

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_be.hex_53.Thm_QuantumChannel_hasKraus_of_choiPositive
import Theorems.hex_cf.hex_2c.Thm_QuantumChannel_hasStinespring_of_hasKraus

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
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    ChoiPositive b Φ → HasStinespring Φ :=
  hasStinespring_of_hasKraus Φ ∘
    hasKraus_of_choiPositive b Φ
end QuantumChannel
