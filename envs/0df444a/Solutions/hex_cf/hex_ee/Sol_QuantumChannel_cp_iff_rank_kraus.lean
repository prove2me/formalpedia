-- Prove2me | solution 1 for QuantumChannel.cp_iff_rank_kraus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:57:48.582151+00:00
-- url     : https://prove2.me/submissions/1f1ec160-ec89-40b9-bbc1-4d91b23d50dd

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_44.hex_0e.Thm_QuantumChannel_hasRankKraus_of_cp
import Theorems.hex_a6.hex_ac.Thm_QuantumChannel_cp_of_hasRankKraus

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
    {κ : Type*} [DecidableEq κ] [Fintype κ]
    (b : Module.Basis κ ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    IsCompletelyPositive Φ ↔ HasRankKraus b Φ := by
  exact ⟨hasRankKraus_of_cp b Φ,
    cp_of_hasRankKraus b Φ⟩
end QuantumChannel
