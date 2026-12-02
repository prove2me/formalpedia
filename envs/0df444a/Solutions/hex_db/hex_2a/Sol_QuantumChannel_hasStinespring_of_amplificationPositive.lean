-- Prove2me | solution 1 for QuantumChannel.hasStinespring_of_amplificationPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:53:44.980162+00:00
-- url     : https://prove2.me/submissions/6a43d130-9c72-4268-82a1-725eda25ffef

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_cf.hex_2c.Thm_QuantumChannel_hasStinespring_of_hasKraus
import Theorems.hex_49.hex_29.Thm_QuantumChannel_hasKraus_of_amplificationPositive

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
    (Φ : T ℋ₁ ℋ₂) :
    AmplificationPositive Φ → HasStinespring Φ :=
  hasStinespring_of_hasKraus Φ ∘
    hasKraus_of_amplificationPositive Φ
end QuantumChannel
