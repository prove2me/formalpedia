-- Prove2me | solution 1 for QuantumChannel.isCompletelyPositive_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:51:49.276585+00:00
-- url     : https://prove2.me/submissions/74560a8a-bc33-46c9-9494-a837a395d7d7

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Theorems.hex_28.hex_10.Thm_QuantumChannel_traceOutRight_le_traceOutRight
import Theorems.hex_46.hex_ac.Thm_QuantumChannel_isCompletelyPositive_iff_cstarMatrix_nonneg

attribute [local gcongr] QuantumChannel.traceOutRight_le_traceOutRight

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
    {ℋ₃ : Type w} [Qudit ℋ₃]
    (Φ : (L ℋ₁) →ₗ[ℂ] (L ℋ₂)) (Ψ : (L ℋ₂) →ₗ[ℂ] (L ℋ₃))
    (hΦ : IsCompletelyPositive Φ)
    (hΨ : IsCompletelyPositive Ψ) :
    IsCompletelyPositive (Ψ.comp Φ) := by
  refine (isCompletelyPositive_iff_cstarMatrix_nonneg (Ψ.comp Φ)).mpr ?_
  intro k M hM
  rw [← show (M.map Φ).map Ψ = M.map (Ψ.comp Φ) by
    ext i j X
    simp [CStarMatrix.map_apply]]
  exact (isCompletelyPositive_iff_cstarMatrix_nonneg Ψ).mp hΨ k _
    ((isCompletelyPositive_iff_cstarMatrix_nonneg Φ).mp hΦ k M hM)
end QuantumChannel
