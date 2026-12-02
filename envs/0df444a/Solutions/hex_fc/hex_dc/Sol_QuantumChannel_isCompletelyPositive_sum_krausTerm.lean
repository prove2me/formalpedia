-- Prove2me | solution 1 for QuantumChannel.isCompletelyPositive_sum_krausTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:48:23.552065+00:00
-- url     : https://prove2.me/submissions/da85c465-2af0-4232-b972-8a9e99dfc320

import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
import Theorems.hex_ad.hex_28.Thm_QuantumChannel_isCompletelyPositive_krausTerm
import Theorems.hex_46.hex_ac.Thm_QuantumChannel_isCompletelyPositive_iff_cstarMatrix_nonneg


set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
namespace QuantumChannel
theorem _root_.solution
    {σ : Type*} [Fintype σ]
    (V : σ → (ℋ₁ →ₗ[ℂ] ℋ₂)) :
    IsCompletelyPositive (∑ r, krausTerm (V r)) := by
  letI : Ring (L ℋ₁) := Module.End.instRing
  letI : Ring (L ℋ₂) := Module.End.instRing
  letI : AddCommGroup (L ℋ₁) := Module.End.instRing.toAddCommGroup
  letI : AddCommGroup (L ℋ₂) := Module.End.instRing.toAddCommGroup
  letI : Module ℂ (L ℋ₁) := LinearMap.module
  letI : Module ℂ (L ℋ₂) := LinearMap.module
  classical
  refine (isCompletelyPositive_iff_cstarMatrix_nonneg (∑ r, krausTerm (V r))).mpr ?_
  intro k M hM
  let mapped : ((L ℋ₁) →ₗ[ℂ] (L ℋ₂)) →+
      CStarMatrix (Fin k) (Fin k) (L ℋ₂) := {
    toFun := fun Ψ => M.map Ψ
    map_zero' := by
      ext i j x
      simp [CStarMatrix.map_apply]
    map_add' := by
      intro Ψ Θ
      ext i j x
      simp [CStarMatrix.map_apply] }
  change 0 ≤ mapped (∑ r, krausTerm (V r))
  rw [map_sum]
  exact Finset.sum_nonneg fun r _ =>
    (isCompletelyPositive_iff_cstarMatrix_nonneg (krausTerm (V r))).mp
      (isCompletelyPositive_krausTerm (V r)) k M hM
end QuantumChannel
