-- Prove2me | solution 1 for QuantumChannel.trace_outer_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:42:20.606017+00:00
-- url     : https://prove2.me/submissions/b3a48e4b-d5d6-42b8-a817-eea419957e77

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus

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
    {E : Type u} [Qudit E] (u v : E) :
    Tr (outer_product u v) = inner ℂ u v := by
  rw [outer_product_eq_rankOne]
  simpa using InnerProductSpace.trace_rankOne (𝕜 := ℂ) (E := E) v u
end QuantumChannel
