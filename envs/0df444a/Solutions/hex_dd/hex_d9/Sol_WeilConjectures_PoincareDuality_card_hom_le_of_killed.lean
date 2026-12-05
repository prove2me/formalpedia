-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.card_hom_le_of_killed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:26:17.425343+00:00
-- url     : https://prove2.me/submissions/ffa18561-d2e3-4f82-8396-16aeabfa847e

import Mathlib
import Definitions.hex_51.hex_a3.Def_WeilConjectures_PoincareDuality_CurveDualityAux

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.card_hom_le_of_killed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicCurve FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality

/-- Homomorphisms of a finite torsion group to the coefficients -/
theorem _root_.solution (K : Type) [Field K] [IsAlgClosed K]
    {A : Type*} [AddCommGroup A] [Finite A] (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ)
    (hn : ((ℓ ^ (ν + 1) : ℕ) : K) ≠ 0) (hA : ∀ a : A, ℓ ^ (ν + 1) • a = 0) :
    Nat.card (A →+ QlZl ℓ) ≤ Nat.card A := by
  let n := ℓ ^ (ν + 1)
  haveI : NeZero n := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  haveI : NeZero (n : K) := ⟨hn⟩
  have hExp : Monoid.exponent (Multiplicative A) ∣ n :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun a => hA a.toAdd
  haveI : HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative A)) :=
    HasEnoughRootsOfUnity.of_dvd K hExp
  have hc := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative A) K
  haveI : Finite (Multiplicative A →* Kˣ) :=
    Nat.finite_of_card_ne_zero (hc.trans_ne Nat.card_pos.ne')
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  let η : Kˣ := hζ.toRootsOfUnity.val
  have hη : IsPrimitiveRoot η n := IsPrimitiveRoot.coe_units_iff.mp hζ
  let P := (nsmulAddMonoidHom (α := QlZl ℓ) n).ker
  let e : ZMod n ≃+ P :=
    { toEquiv := CurveDu.torsEquiv ℓ ν
      map_add' := fun a b => Subtype.ext (map_add (ExtQ.iotaQ0 ℓ ν) a b) }
  let u : ZMod n →+ Additive Kˣ :=
    (Subgroup.zpowers η).subtype.toAdditive.comp hη.zmodEquivZPowers.toAddMonoidHom
  have hu : Function.Injective u := Subtype.val_injective.comp hη.zmodEquivZPowers.injective
  let lift (f : A →+ QlZl ℓ) : A →+ P :=
    { toFun := fun a => ⟨f a, by
        change n • f a = 0
        rw [← map_nsmul, hA, map_zero]⟩
      map_zero' := Subtype.ext f.map_zero
      map_add' := fun a b => Subtype.ext (f.map_add a b) }
  let F (f : A →+ QlZl ℓ) : Multiplicative A →* Kˣ :=
    AddMonoidHom.toMultiplicativeLeft ((u.comp e.symm.toAddMonoidHom).comp (lift f))
  have hF : Function.Injective F := by
    intro f g h
    have he := AddMonoidHom.toMultiplicativeLeft.injective h
    ext a
    exact congrArg Subtype.val (e.symm.injective (hu (DFunLike.congr_fun he a)))
  exact (Nat.card_le_card_of_injective F hF).trans_eq hc

end WeilConjectures.PoincareDuality
end

end
