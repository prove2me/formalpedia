-- Prove2me | solution 1 for GlobalTheory.KZ.H3.cls_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:20:05.69697+00:00
-- url     : https://prove2.me/submissions/53790778-1580-4287-a763-1fbbc652fff7

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Theorems.hex_12.hex_13.Thm_GlobalTheory_KZ_ClsMod_mk_tmul
import Theorems.hex_f7.hex_b6.Thm_GlobalTheory_KZ_ClsMod_exists_mk
import Theorems.hex_de.hex_5a.Thm_GlobalTheory_KZ_ClsMod_mk_eq_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
noncomputable section
open GlobalTheory.KZ.ClsMod
namespace GlobalTheory.KZ.H3
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime], ∀ n : ℕ, (∀ y, ∃ f, X.cls l n f = y) ∧ (∀ f f' : X.Kˣ, X.cls l n f = X.cls l n f' ↔ ∃ g : X.Kˣ, f = f' * g ^ (l ^ n)) ∧ (∀ f f' : X.Kˣ, X.cls l n (f * f') = X.cls l n f + X.cls l n f') ∧ X.cls l n 1 = 0 ∧ (∀ (c : ℤ_[l]) (f : X.Kˣ), c • X.cls l n f = X.cls l n (f ^ (PadicInt.toZModPow n c).val)) ∧ (∀ (φ : X.K ≃+* X.K) (x : X.Khat l) (f : X.Kˣ), AdicCompletion.eval (idl l) (X.Kl l) n x = X.cls l n f → AdicCompletion.eval (idl l) (X.Kl l) n (X.kmap l φ x) = X.cls l n (Units.map φ.toMonoidHom f)) ∧ (∀ (x : X.Khat l) (f : X.Kˣ), AdicCompletion.eval (idl l) (X.Kl l) (n + 1) x = X.cls l (n + 1) f → AdicCompletion.eval (idl l) (X.Kl l) n x = X.cls l n f) := by
  intro Ω _ _ ε X l _ n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨g, hg⟩ := exists_mk n y
    exact ⟨Additive.toMul g, hg⟩
  · intro f f'
    unfold Tower.cls
    rw [mk_eq_iff]
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨Additive.toMul h, ?_⟩
      apply Additive.ofMul.injective
      rw [hh, ofMul_mul, ofMul_pow]; rfl
    · rintro ⟨g, rfl⟩
      exact ⟨Additive.ofMul g, by rw [ofMul_mul, ofMul_pow]⟩
  · intro f f'
    unfold Tower.cls
    rw [ofMul_mul, TensorProduct.tmul_add, Submodule.Quotient.mk_add]
  · unfold Tower.cls
    rw [ofMul_one, TensorProduct.tmul_zero, Submodule.Quotient.mk_zero]
  · intro c f
    unfold Tower.cls
    rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one, mk_tmul, ofMul_pow]
  · intro φ x f hx
    rw [AdicCompletion.eval_apply] at hx ⊢
    have e := AdicCompletion.map_val_apply (idl l)
      (LinearMap.baseChange ℤ_[l] (AddMonoidHom.toIntLinearMap (MonoidHom.toAdditive (Units.map φ.toMonoidHom)))) (n := n) x
    refine (e.trans ?_)
    rw [hx, Tower.cls, LinearMap.reduceModIdeal_apply, LinearMap.baseChange_tmul]
    rfl
  · intro x f hx
    rw [AdicCompletion.eval_apply] at hx ⊢
    rw [← AdicCompletion.transitionMap_comp_eval_apply (idl l) (X.Kl l) (Nat.le_succ n) x, hx]
    rfl
end GlobalTheory.KZ.H3
