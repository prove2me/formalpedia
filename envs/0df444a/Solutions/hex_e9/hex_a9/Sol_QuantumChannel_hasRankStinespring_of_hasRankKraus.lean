-- Prove2me | solution 1 for QuantumChannel.hasRankStinespring_of_hasRankKraus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:53:09.854173+00:00
-- url     : https://prove2.me/submissions/2fd138a8-40e1-474e-85c8-d9836dadbd4a

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_3f.hex_06.Thm_QuantumChannel_stinespringRep_of_krausRep
import Theorems.hex_7e.hex_a9.Thm_QuantumChannel_finrank_kraus_environment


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
    HasRankKraus b Φ → HasRankStinespring b Φ := by
  rintro ⟨κ, hκ, hκ', hcard, hΦ⟩
  letI : DecidableEq κ := hκ
  letI : Fintype κ := hκ'
  refine ⟨EuclideanSpace ℂ κ, inferInstance, ?_, ?_⟩
  · rw [finrank_kraus_environment]
    exact hcard
  · exact stinespringRep_of_krausRep (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) Φ hΦ
end QuantumChannel
