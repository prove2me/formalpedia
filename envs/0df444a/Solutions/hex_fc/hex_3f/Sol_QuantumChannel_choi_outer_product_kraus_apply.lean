-- Prove2me | solution 1 for QuantumChannel.choi_outer_product_kraus_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:49:05.28306+00:00
-- url     : https://prove2.me/submissions/0dca71be-e103-433f-99db-0da0d81509c3

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Theorems.hex_a6.hex_14.Thm_QuantumChannel_choi_injective
import Theorems.hex_7b.hex_43.Thm_QuantumChannel_choi_kraus_expansion
import Theorems.hex_02.hex_1d.Thm_QuantumChannel_vecLinearEquiv_toLinearMap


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
    {κ : Type u} [DecidableEq κ] [Fintype κ]
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂)
    (u : κ → ℋ₂ ⊗[ℂ] ℋ₁)
    (hΦ : choi b Φ = ∑ a : κ, outer_product (u a) (u a))
    (X : L ℋ₁) :
    let A : κ → (ℋ₁ →ₗ[ℂ] ℋ₂) :=
      fun a => (vecLinearEquiv (ℋ₁ := ℋ₂) b).symm (u a)
    Φ X = ∑ a : κ, (A a).comp (X.comp (LinearMap.adjoint (A a))) := by
  classical
  let A : κ → (ℋ₁ →ₗ[ℂ] ℋ₂) :=
    fun a => (vecLinearEquiv (ℋ₁ := ℋ₂) b).symm (u a)
  let Ψ : T ℋ₁ ℋ₂ := ∑ a : κ, krausTerm (A a)
  have hvec : ∀ a : κ, vec b (A a) = u a := by
    intro a
    rw [← vecLinearEquiv_toLinearMap (ℋ₁ := ℋ₂) b]
    exact LinearEquiv.apply_symm_apply (vecLinearEquiv (ℋ₁ := ℋ₂) b) (u a)
  have hΨ : choi b Ψ = choi b Φ := by
    calc
      choi b Ψ = ∑ a : κ, outer_product (vec b (A a)) (vec b (A a)) := by
        simpa [Ψ] using choi_kraus_expansion b A
      _ = ∑ a : κ, outer_product (u a) (u a) := by simp_rw [hvec]
      _ = choi b Φ := hΦ.symm
  have hmap : Ψ = Φ := choi_injective b hΨ
  simpa [Ψ, krausTerm] using (LinearMap.congr_fun hmap X).symm
end QuantumChannel
