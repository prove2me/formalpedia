-- Prove2me | solution 1 for QuantumChannel.tensorRightSlice_expand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:47:29.828965+00:00
-- url     : https://prove2.me/submissions/6e4607f7-f499-42f0-a801-1180b422a28a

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
    {κ : Type*} [Fintype κ]
    {E : Type u} {F : Type v} [Qudit E] [Qudit F]
    (b : OrthonormalBasis κ ℂ F) (z : E ⊗[ℂ] F) :
    z = ∑ i : κ, tensorRightSlice (E := E) (F := F) b i z ⊗ₜ[ℂ] b i := by
  refine TensorProduct.induction_on z ?_ ?_ ?_
  · simp
  · intro x y
    calc
      x ⊗ₜ[ℂ] y = x ⊗ₜ[ℂ] (∑ i : κ, b.repr y i • b i) := by
        rw [b.sum_repr]
      _ = ∑ i : κ, x ⊗ₜ[ℂ] (b.repr y i • b i) := by
        rw [TensorProduct.tmul_sum]
      _ = ∑ i : κ, (b.toBasis.coord i y • x) ⊗ₜ[ℂ] b i := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        simp [OrthonormalBasis.repr_apply_apply]
  · intro x y hx hy
    calc
      x + y =
          ∑ i, (tensorRightSlice (E := E) (F := F) b i) x ⊗ₜ[ℂ] b i +
            ∑ i, (tensorRightSlice (E := E) (F := F) b i) y ⊗ₜ[ℂ] b i := by
            exact congrArg₂ (fun a b => a + b) hx hy
      _ =
          ∑ i,
            ((tensorRightSlice (E := E) (F := F) b i) x ⊗ₜ[ℂ] b i +
              (tensorRightSlice (E := E) (F := F) b i) y ⊗ₜ[ℂ] b i) := by
            rw [Finset.sum_add_distrib]
      _ =
          ∑ i,
            ((tensorRightSlice (E := E) (F := F) b i) x +
              (tensorRightSlice (E := E) (F := F) b i) y) ⊗ₜ[ℂ] b i := by
            simp [TensorProduct.add_tmul]
      _ =
          ∑ i, (tensorRightSlice (E := E) (F := F) b i) (x + y) ⊗ₜ[ℂ] b i := by
            simp [map_add]
end QuantumChannel
