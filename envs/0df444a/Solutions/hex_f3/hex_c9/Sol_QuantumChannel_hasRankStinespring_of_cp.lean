-- Prove2me | solution 1 for QuantumChannel.hasRankStinespring_of_cp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:53:47.598225+00:00
-- url     : https://prove2.me/submissions/40e79c91-047a-45f7-9fb9-d39a08debef1

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_e9.hex_a9.Thm_QuantumChannel_hasRankStinespring_of_hasRankKraus
import Theorems.hex_44.hex_0e.Thm_QuantumChannel_hasRankKraus_of_cp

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
    IsCompletelyPositive Φ → HasRankStinespring b Φ :=
  hasRankStinespring_of_hasRankKraus b Φ ∘
    hasRankKraus_of_cp b Φ
end QuantumChannel
