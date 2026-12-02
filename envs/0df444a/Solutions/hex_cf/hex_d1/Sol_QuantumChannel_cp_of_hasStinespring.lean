-- Prove2me | solution 1 for QuantumChannel.cp_of_hasStinespring
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:53:09.044504+00:00
-- url     : https://prove2.me/submissions/1dd3173e-1411-482a-bbe7-96e707c17e2d

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_a1.hex_5a.Thm_QuantumChannel_stinespring_cstarMatrix_nonneg
import Theorems.hex_46.hex_ac.Thm_QuantumChannel_isCompletelyPositive_iff_cstarMatrix_nonneg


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
    HasStinespring Φ → IsCompletelyPositive Φ := by
  rintro ⟨ℋ₃, inst, hΦ⟩
  letI : Qudit ℋ₃ := inst
  exact (isCompletelyPositive_iff_cstarMatrix_nonneg Φ).mpr
    (stinespring_cstarMatrix_nonneg Φ hΦ)
end QuantumChannel
