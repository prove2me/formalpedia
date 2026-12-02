-- Prove2me | solution 1 for QuantumChannel.choi_iff_kraus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:57:04.184924+00:00
-- url     : https://prove2.me/submissions/3038deb9-c767-4261-a18d-24139d00a462

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_be.hex_53.Thm_QuantumChannel_hasKraus_of_choiPositive
import Theorems.hex_00.hex_4e.Thm_QuantumChannel_choiPositive_of_hasKraus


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
    ChoiPositive b Φ ↔ HasKraus Φ := by
  exact ⟨hasKraus_of_choiPositive b Φ, choiPositive_of_hasKraus b Φ⟩
end QuantumChannel
