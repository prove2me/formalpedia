-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.diesLocally_A1_one
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:20:09.509764+00:00
-- url     : https://prove2.me/submissions/3f312782-13f6-4f89-b130-2e00eb6ebd51

import Mathlib
import Theorems.hex_37.hex_26.Thm_WeilConjectures_Etale_diesLocally_A1_one_of_H1
import Definitions.hex_d6.hex_14.Def_WeilConjectures_PoincareDuality_AcycLocalMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.diesLocally_A1_one`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.PoincareDuality.AcycLocal.finite_Lam

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale

section KeyLemma

variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {A : Type} [CommRing A]
  [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] [IsNoetherianRing A]
  (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
  {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of (Polynomial A)))
  (ha₁ : IsClosed ({a default} : Set (Spec (.of (Polynomial A)))))
  (ha₂ : (a ≫ piA1 A) default = IsLocalRing.closedPoint A)
  (hK : IsAlgOver (baseK t).hom)

include hA hℓ ha₁ ha₂ hK

/-- Local acyclicity of the affine line in degree one -/
theorem _root_.solution : DiesLocally t (piA1 A) a (Lam.{0} ℓ ν) 1 :=
  WeilConjectures.Etale.diesLocally_A1_one_of_H1 ℓ ν hA hℓ t a ha₁ ha₂ hK

end KeyLemma

section Assembly

variable {A : Type}
  [CommRing A]
  {K : Type}
  [Field K]
  (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}}
  (c : X ⟶ Spec (.of (Polynomial A)))
  [AlgebraicGeometry.Etale c]
  {Ω : Type}
  [Field Ω]
  (a : Spec (.of Ω) ⟶ X)

end Assembly

section E2

variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {A : Type} [CommRing A]
  [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] [IsNoetherianRing A]
  (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
  {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (c : X ⟶ Spec (.of (Polynomial A))) [AlgebraicGeometry.Etale c]
  [QuasiCompact c] [QuasiSeparated c]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ X)
  (ha₁ : IsClosed ({(a ≫ c) default} : Set (Spec (.of (Polynomial A)))))
  (ha₂ : (a ≫ c ≫ piA1 A) default = IsLocalRing.closedPoint A)
  (hK : IsAlgOver (baseK t).hom)

include hA hℓ ha₁ ha₂ hK

end E2

end WeilConjectures.PoincareDuality.AcycLocal
end

end
