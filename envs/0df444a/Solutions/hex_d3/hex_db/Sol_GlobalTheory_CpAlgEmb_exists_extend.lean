-- Prove2me | solution 1 for GlobalTheory.CpAlgEmb.exists_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:43:53.617534+00:00
-- url     : https://prove2.me/submissions/96d2dc8a-a5e8-4754-ba59-5f0e7fd061e2

import Mathlib
import Definitions.hex_1f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingsSameNormConjugate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CpAlgEmb
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.CpAlgEmb
theorem _root_.solution {Ω : Type} [Field Ω] (j j' : Ω →+* ℂ_[p]) (hd : DenseRange j)
    (h : ∀ x, ‖j' x‖ = ‖j x‖) :
    ∃ t : ℂ_[p] →+* ℂ_[p], Continuous t ∧ (∀ z, ‖t z‖ = ‖z‖) ∧ ∀ x, t (j x) = j' x := by
  let : NormedField Ω := NormedField.induced Ω ℂ_[p] j j.injective
  have hj : Isometry j := AddMonoidHomClass.isometry_of_norm j fun _ => rfl
  have hf : Isometry j' := AddMonoidHomClass.isometry_of_norm j' fun x => h x
  let t : ℂ_[p] →+* ℂ_[p] :=
    IsDenseInducing.extendRingHom hj.isUniformInducing hd hf.uniformContinuous
  have ht : ∀ x, t (j x) = j' x := fun x =>
    uniformly_extend_of_ind hj.isUniformInducing hd hf.uniformContinuous x
  have htc : Continuous t :=
    (uniformContinuous_uniformly_extend hj.isUniformInducing hd hf.uniformContinuous).continuous
  refine ⟨t, htc, fun z => ?_, ht⟩
  have := hd.equalizer (continuous_norm.comp htc) continuous_norm
    (funext fun x => by simp only [Function.comp_apply, ht, h])
  exact congrFun this z
end GlobalTheory.CpAlgEmb
