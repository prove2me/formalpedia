-- Prove2me | solution 1 for WeilConjectures.Etale.SepLimit.exists_tensor_finSub
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:08:43.323181+00:00
-- url     : https://prove2.me/submissions/5528b23e-d2cb-4977-ab9d-d1c6318ca6f6

import Mathlib
import Definitions.hex_83.hex_b7.Def_WeilConjectures_Etale_SepLimit_IsLimitEtaleConeDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.SepLimit.exists_tensor_finSub`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct IntermediateField

namespace WeilConjectures.Etale.SepLimit

variable (F Ks : Type) [Field F] [Field Ks] [Algebra F Ks]

variable (C : Type) [CommRing C] [Algebra F C]

/-- Elements of $C\otimes_FK_s$ come from a finite subextension -/
theorem _root_.solution [Algebra.IsAlgebraic F Ks] (x : C ⊗[F] Ks) :
    ∃ (L : FinSub F Ks) (y : C ⊗[F] L.1),
      Algebra.TensorProduct.map (AlgHom.id F C) (IsScalarTower.toAlgHom F L.1 Ks) y = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨Classical.arbitrary _, 0, map_zero _⟩
  | tmul c k =>
    exact ⟨⟨F⟮k⟯, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral k)⟩,
      c ⊗ₜ[F] (⟨k, mem_adjoin_simple_self F k⟩ : F⟮k⟯), rfl⟩
  | add x y hx hy =>
    obtain ⟨L₁, x₁, rfl⟩ := hx
    obtain ⟨L₂, y₂, rfl⟩ := hy
    have := L₁.2
    have := L₂.2
    let L : FinSub F Ks := ⟨L₁.1 ⊔ L₂.1, inferInstance⟩
    have h₁ : L₁.1 ≤ L.1 := le_sup_left
    have h₂ : L₂.1 ≤ L.1 := le_sup_right
    refine ⟨L, Algebra.TensorProduct.map (AlgHom.id F C) (IntermediateField.inclusion h₁) x₁ +
      Algebra.TensorProduct.map (AlgHom.id F C) (IntermediateField.inclusion h₂) y₂, ?_⟩
    rw [map_add, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
      ← Algebra.TensorProduct.map_comp]
    rfl

end WeilConjectures.Etale.SepLimit
end

end
