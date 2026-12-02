-- Prove2me | solution 1 for QuantumChannel.isPositiveMap_of_hasKraus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:38:21.788841+00:00
-- url     : https://prove2.me/submissions/85ed7d23-c956-4819-81eb-80c997462648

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
namespace QuantumChannel
theorem _root_.solution
    (Φ : T ℋ₁ ℋ₂) :
    HasKraus Φ → IsPositiveMap Φ := by
  rintro ⟨κ, hκ, hκ', A, hA⟩ X hX
  letI : DecidableEq κ := hκ
  letI : Fintype κ := hκ'
  rw [hA X]
  exact Finset.sum_nonneg fun a _ =>
    isPositiveMap_conjugate (ℋ₁ := ℋ₁) (ℋ₃ := ℋ₂) (A a) X hX
end QuantumChannel
