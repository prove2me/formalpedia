-- Prove2me | solution 1 for QuantumChannel.hasStinespring_of_hasKraus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:53:04.830191+00:00
-- url     : https://prove2.me/submissions/60da5104-b837-47e4-96c0-3b3c3648d7be

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_3f.hex_06.Thm_QuantumChannel_stinespringRep_of_krausRep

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
    HasKraus Φ → HasStinespring Φ := by
  rintro ⟨κ, hκ, hκ', hΦ⟩
  letI : DecidableEq κ := hκ
  letI : Fintype κ := hκ'
  exact ⟨EuclideanSpace ℂ κ, inferInstance,
    stinespringRep_of_krausRep (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) Φ hΦ⟩
end QuantumChannel
