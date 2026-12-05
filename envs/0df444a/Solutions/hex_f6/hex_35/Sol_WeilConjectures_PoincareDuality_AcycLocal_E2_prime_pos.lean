-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.E2_prime_pos
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:46:29.861717+00:00
-- url     : https://prove2.me/submissions/4451e9bb-aa83-4f77-8ce6-2f3178453f65

import Mathlib
import Theorems.hex_c1.hex_44.Thm_WeilConjectures_PoincareDuality_AcycLocal_diesLocally_A1_one
import Theorems.hex_f7.hex_1b.Thm_WeilConjectures_PoincareDuality_AffineCurve_subsingleton_Hfin_affine_sepClosed
import Definitions.hex_d6.hex_14.Def_WeilConjectures_PoincareDuality_AcycLocalMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.E2_prime_pos`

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

theorem diesLocally_A1_ge_two (v : ℕ) (hv : 2 ≤ v) :
    DiesLocally t (piA1 A) a (Lam.{0} ℓ ν) v := by
  intro N x
  obtain ⟨V, hV, hlV, -⟩ := exists_isAffineOpen_mem_and_subset (X := N.U)
    (x := N.l (default : Spec (.of Ω))) (U := ⊤) trivial
  have hr : Set.range N.l ⊆ Set.range V.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι, Subsingleton.elim y default]
    exact hlV
  refine ⟨V.toScheme, V.ι, inferInstance, IsOpenImmersion.lift V.ι N.l hr,
    IsOpenImmersion.lift_fac _ _ _, ?_⟩
  haveI : IsAffine V.toScheme := hV
  haveI := TraceFormula.Finiteness.smoothOfRelativeDimension_SpecMap_C A
  haveI : SmoothOfRelativeDimension 1 (V.ι ≫ N.u ≫ piA1 A) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + (0 + 1)) (V.ι ≫ N.u ≫ piA1 A))
  haveI hbc : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension.{0} 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  haveI : SmoothOfRelativeDimension 1 (pullback.snd (V.ι ≫ N.u ≫ piA1 A) t) :=
    hbc.of_isPullback (IsPullback.of_hasPullback (V.ι ≫ N.u ≫ piA1 A) t) inferInstance
  haveI : IsAffine (fib t (V.ι ≫ N.u ≫ piA1 A)) := inferInstance
  have hℓK : (ℓ : K) ≠ 0 := by
    rw [← map_natCast (baseK t).hom]
    exact ((hℓ.map (baseK t).hom).ne_zero)
  have h := AffineCurve.subsingleton_Hfin_affine_sepClosed ℓ ν
    (pullback.snd (V.ι ≫ N.u ≫ piA1 A) t) hℓK v hv
  exact @Subsingleton.elim _ h _ _

theorem diesLocally_A1 (v : ℕ) (hv : 0 < v) : DiesLocally t (piA1 A) a (Lam.{0} ℓ ν) v := by
  rcases Nat.lt_or_ge v 2 with h | h
  · obtain rfl : v = 1 := by omega
    exact diesLocally_A1_one ℓ ν hA hℓ t a ha₁ ha₂ hK
  · exact diesLocally_A1_ge_two ℓ ν hA hℓ t a ha₁ ha₂ hK v h

end KeyLemma

section Assembly

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (c : X ⟶ Spec (.of (Polynomial A))) [AlgebraicGeometry.Etale c]
  {Ω : Type} [Field Ω] (a : Spec (.of Ω) ⟶ X) (Λ : Ab.{1})

theorem diesLocally_of_etale (v : ℕ) (h : DiesLocally t (piA1 A) (a ≫ c) Λ v) :
    DiesLocally t (c ≫ piA1 A) a Λ v := by
  intro N x
  let N' : EtNbhd (a ≫ c) := ⟨N.U, N.u ≫ c, inferInstance, N.l, by rw [← Category.assoc, N.fac]⟩
  have key : ∀ g : N.U ⟶ Spec (.of A), g = N'.u ≫ piA1 A →
      ∀ y : SmallEtaleCohomology (fib t g) (const _ Λ) v,
        ∃ (U' : Scheme.{0}) (w : U' ⟶ N.U) (_ : AlgebraicGeometry.Etale w)
          (l' : Spec (.of Ω) ⟶ U') (_ : l' ≫ w = N.l), pullbackH (fibMap t g w) Λ v y = 0 := by
    rintro g rfl y
    exact h N' y
  exact key _ (by simp [N']) x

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

omit [QuasiCompact c] [QuasiSeparated c] in

/-- Local acyclicity of the affine line in positive degrees -/
theorem _root_.solution (v : ℕ) (hv : 0 < v) : DiesLocally t (c ≫ piA1 A) a (Lam.{0} ℓ ν) v := by
  have ha₂' : ((a ≫ c) ≫ piA1 A) default = IsLocalRing.closedPoint A := by
    rw [Category.assoc]; exact ha₂
  exact diesLocally_of_etale t c a _ v (diesLocally_A1 ℓ ν hA hℓ t (a ≫ c) ha₁ ha₂' hK v hv)

end E2

end WeilConjectures.PoincareDuality.AcycLocal
end

end
