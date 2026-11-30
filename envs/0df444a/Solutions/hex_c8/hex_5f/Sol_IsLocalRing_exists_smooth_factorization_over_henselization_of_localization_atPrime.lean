-- Prove2me | solution 1 for IsLocalRing.exists_smooth_factorization_over_henselization_of_localization_atPrime
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @tomasz
-- created : 2026-11-28T11:52:19.713662+00:00
-- url     : https://prove2.me/submissions/b164f5a5-fcef-4246-bc5c-7582646e9106
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_53.hex_d8.Def_Algebra_RegularSmoothFilteredPresentation
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RingHom.Smooth
import Theorems.hex_d9.hex_94.Thm_AdicCompletion_isNoetherianRing_of_noetherian_local
import Theorems.hex_0d.hex_12.Thm_Algebra_hasSmoothFilteredPresentation_of_flat_of_geometricallyRegularFibers
import Theorems.hex_59.hex_cc.Thm_IsLocalRing_isRegularRing_baseChange_nonclosed_formalFiber_of_henselization

noncomputable section

section

section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open IsLocalRing TensorProduct
universe u

namespace PhilipponCompletionClosedFiber

variable (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

abbrev Completed := AdicCompletion (maximalIdeal A) A

theorem approximation (c : Completed A) :
    ∃ a : A, c - algebraMap A (Completed A) a ∈
      (maximalIdeal A).map (algebraMap A (Completed A)) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ (maximalIdeal A) c)
  refine ⟨a, ?_⟩
  rw [← AdicCompletion.ker_evalOneₐ_eq_map (maximalIdeal A)
    (maximalIdeal A).fg_of_isNoetherianRing, RingHom.mem_ker, map_sub]
  change AdicCompletion.evalOneₐ (maximalIdeal A) c - Ideal.Quotient.mk (maximalIdeal A) a = 0
  exact sub_eq_zero.mpr ha.symm

end PhilipponCompletionClosedFiber

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsLocalRing
open scoped TensorProduct


namespace PhilipponCompletionClosedFormalFiber

universe u v

variable (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

private abbrev C := AdicCompletion (maximalIdeal R) R
private abbrev k := (maximalIdeal R).ResidueField
private abbrev F := (maximalIdeal R).Fiber (C R)

/-- The closed formal fiber of a Noetherian local ring is its residue field. -/
def closedFiberEquiv : k R ≃ₐ[k R] F R := by
  let p := maximalIdeal R
  let i := Algebra.ofId (k R) (F R)
  let j : C R →ₐ[R] F R := Algebra.TensorProduct.includeRight
  let q : C R →ₐ[R] k R :=
    (IsScalarTower.toAlgHom R (R ⧸ p) (k R)).comp (AdicCompletion.evalOneₐ p)
  let f : F R →ₐ[k R] k R :=
    Algebra.TensorProduct.lift (AlgHom.id (k R) (k R)) q (fun _ _ => Commute.all _ _)
  have hi : Function.LeftInverse f i := by
    intro a
    change f (algebraMap (k R) (F R) a) = a
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using f.commutes a
  have har (r : R) : j (algebraMap R (C R) r) = i (algebraMap R (k R) r) := by
    rw [j.commutes, IsScalarTower.algebraMap_apply R (k R) (F R)]
    rfl
  have hker : p.map (algebraMap R (C R)) ≤ RingHom.ker j.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change j (algebraMap R (C R) r) = 0
    rw [har, Ideal.algebraMap_residueField_eq_zero.mpr hr, map_zero]
  refine AlgEquiv.ofBijective i ⟨hi.injective, ?_⟩
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, i.map_zero⟩
  | add z w hz hw =>
    obtain ⟨a, rfl⟩ := hz
    obtain ⟨b, rfl⟩ := hw
    exact ⟨a + b, i.map_add a b⟩
  | tmul a c =>
    obtain ⟨r, hr⟩ := PhilipponCompletionClosedFiber.approximation R c
    have hc : j c = j (algebraMap R (C R) r) := by
      have hz : j (c - algebraMap R (C R) r) = 0 := hker hr
      simpa only [map_sub, sub_eq_zero] using hz
    refine ⟨a * algebraMap R (k R) r, ?_⟩
    rw [map_mul, ← har, ← hc]
    change (a ⊗ₜ[R] (1 : C R)) * ((1 : k R) ⊗ₜ[R] c) = a ⊗ₜ[R] c
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Extending the residue field of the closed formal fiber gives a regular
ring. The field extension can have arbitrary degree. -/
theorem isRegularRing_baseChange_closedFiber (L : Type v) [Field L] [Algebra (k R) L] :
    IsRegularRing (L ⊗[k R] F R) := by
  let e := (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[k R] L) (closedFiberEquiv R).symm).trans
    (Algebra.TensorProduct.rid (k R) (k R) L)
  exact IsRegularRing.of_ringEquiv e.toRingEquiv.symm

end PhilipponCompletionClosedFormalFiber

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open PhilipponSmoothFilteredPresentation (HasSmoothFilteredPresentation)

namespace PhilipponSmoothFilteredFactorization

universe u v w

/-- A map from a finitely presented algebra to a filtered colimit of smooth
algebras factors through a smooth stage. -/
theorem exists_smooth_factorization_of_filtered_cocone
    {R C : Type u} [CommRing R] [CommRing C] [Algebra R C]
    {J : Type w} [Category.{v} J] [IsFiltered J]
    (F : J ⥤ CommRingCat.{u}) (α : (Functor.const J).obj (CommRingCat.of R) ⟶ F)
    (ι : F ⟶ (Functor.const J).obj (CommRingCat.of C))
    (hcolim : IsColimit (Cocone.mk _ ι)) [PreservesColimit F (forget CommRingCat.{u})]
    (hα : ∀ i, α.app i ≫ ι.app i = CommRingCat.ofHom (algebraMap R C))
    (hSmooth : ∀ i, (α.app i).hom.Smooth)
    (B : Type u) [CommRing B] [Algebra R B] [Algebra.FinitePresentation R B]
    (g : B →ₐ[R] C) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E) (_ : Algebra.Smooth R E)
      (j : B →ₐ[R] E) (h : E →ₐ[R] C), h.comp j = g := by
  let T := CommRingCat.of R
  let q : T ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap R B)
  let g' : CommRingCat.of B ⟶ CommRingCat.of C := CommRingCat.ofHom g.toRingHom
  have hq : q.hom.FinitePresentation := RingHom.finitePresentation_algebraMap.mpr inferInstance
  have hg : ∀ i, q ≫ g' = α.app i ≫ ι.app i := fun i =>
    (CommRingCat.hom_ext (RingHom.ext g.commutes)).trans (hα i).symm
  obtain ⟨i, j, hj, hgj⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
    T F α q (Cocone.mk _ ι) hcolim hq g' hg
  let : Algebra R (F.obj i) := (α.app i).hom.toAlgebra
  let : Algebra.Smooth R (F.obj i) := RingHom.smooth_algebraMap.mp (hSmooth i)
  let j' : B →ₐ[R] F.obj i :=
    { toRingHom := j.hom
      commutes' := fun r => ConcreteCategory.congr_hom hj r }
  let h : F.obj i →ₐ[R] C :=
    { toRingHom := (ι.app i).hom
      commutes' := fun r => ConcreteCategory.congr_hom (hα i) r }
  refine ⟨F.obj i, inferInstance, inferInstance, inferInstance, j', h, ?_⟩
  exact AlgHom.ext fun x => (ConcreteCategory.congr_hom hgj x).symm

/-- The existence of a filtered smooth presentation gives factorization
through a smooth algebra for each finitely presented source. -/
theorem exists_smooth_factorization_of_presentation
    {R C : Type u} [CommRing R] [CommRing C] [Algebra R C]
    (H : HasSmoothFilteredPresentation R C)
    (B : Type u) [CommRing B] [Algebra R B] [Algebra.FinitePresentation R B]
    (g : B →ₐ[R] C) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E) (_ : Algebra.Smooth R E)
      (j : B →ₐ[R] E) (h : E →ₐ[R] C), h.comp j = g := by
  obtain ⟨J, _, _, F, α, ι, ⟨hcolim⟩, hα, hSmooth⟩ := H
  exact exists_smooth_factorization_of_filtered_cocone F α ι hcolim hα hSmooth B g

end PhilipponSmoothFilteredFactorization

end

section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
universe u

theorem solution
    (D S R : Type u) [CommRing D] [CommRing S] [CommRing R] [Algebra ℤ D]
    [Algebra.FiniteType ℤ D] (p : Ideal D) [p.IsPrime] [Algebra D S] [IsLocalization p.primeCompl S]
    [IsLocalRing S] [HenselianLocalRing R] [IsNoetherianRing R]
    (b : S →+* R) [IsLocalHom b]
    (h_henselization : ∀ (A : Type u) [CommRing A] [HenselianLocalRing A] (f : S →+* A) [IsLocalHom f],
      ∃! a : R →+* A, IsLocalHom a ∧ a.comp b = f)
    (B : Type u) [CommRing B] [Algebra R B] [Algebra.FinitePresentation R B]
    (g : B →ₐ[R] AdicCompletion (IsLocalRing.maximalIdeal R) R) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E) (_ : Algebra.Smooth R E)
      (j : B →ₐ[R] E) (h : E →ₐ[R] AdicCompletion (IsLocalRing.maximalIdeal R) R),
      h.comp j = g := by
  let C := AdicCompletion (IsLocalRing.maximalIdeal R) R
  let : IsNoetherianRing C := AdicCompletion.isNoetherianRing_of_noetherian_local R
  have hfibers : PhilipponSmoothFilteredPresentation.HasGeometricallyRegularFibers R C := by
    intro q _ L _ _ _
    by_cases hq : q = IsLocalRing.maximalIdeal R
    · subst q
      exact PhilipponCompletionClosedFormalFiber.isRegularRing_baseChange_closedFiber R L
    · exact IsLocalRing.isRegularRing_baseChange_nonclosed_formalFiber_of_henselization D S R p b h_henselization q hq L
  have hpresentation := Algebra.hasSmoothFilteredPresentation_of_flat_of_geometricallyRegularFibers R C inferInstance hfibers
  exact PhilipponSmoothFilteredFactorization.exists_smooth_factorization_of_presentation
    hpresentation B g

end

end
