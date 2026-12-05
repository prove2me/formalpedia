-- Prove2me | solution 1 for WeilConjectures.Etale.oSh_residueField_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:31:51.293796+00:00
-- url     : https://prove2.me/submissions/ce3b2fa5-7403-4af1-a877-97f70a09b046

import Mathlib
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_35.hex_f2.Def_WeilConjectures_HigherDirectImage_SpOSh
import Theorems.hex_bf.hex_e7.Thm_WeilConjectures_HigherDirectImage_Curve_exists_poly_of_etale
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.oSh_residueField_algebraic`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Polynomial
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Curve

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

private theorem poly_mul_inv {A K : Type} [CommRing A] [Field K] (f : A →+* K) {u v : K}
    (hu : ∃ q : A[X], q.map f ≠ 0 ∧ (q.map f).eval u = 0)
    (hv : ∃ q : A[X], q.map f ≠ 0 ∧ (q.map f).eval v = 0) :
    ∃ q : A[X], q.map f ≠ 0 ∧ (q.map f).eval (u * v⁻¹) = 0 := by
  let D := A ⧸ RingHom.ker f
  letI algDK : Algebra D K := f.kerLift.toAlgebra
  haveI kerPrime : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have hinj : Function.Injective (algebraMap D K) := f.kerLift_injective
  have hfD : ∀ q : A[X], q.map f = (q.map (Ideal.Quotient.mk (RingHom.ker f))).map
      (algebraMap D K) := by
    intro q
    rw [Polynomial.map_map]
    congr 1
  have toAlg : ∀ w : K, (∃ q : A[X], q.map f ≠ 0 ∧ (q.map f).eval w = 0) → IsAlgebraic D w := by
    rintro w ⟨q, hq, hqw⟩
    refine ⟨q.map (Ideal.Quotient.mk _), fun h => hq (by rw [hfD, h, Polynomial.map_zero]), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← hfD]
    exact hqw
  have hw : IsAlgebraic D (u * v⁻¹) :=
    (Subalgebra.mem_algebraicClosure D K).mp
      (Subalgebra.mul_mem _ ((Subalgebra.mem_algebraicClosure D K).mpr (toAlg u hu))
        ((Subalgebra.mem_algebraicClosure D K).mpr (toAlg v hv).inv))
  obtain ⟨p, hp, hpw⟩ := hw
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective (Ideal.Quotient.mk (RingHom.ker f))
    Ideal.Quotient.mk_surjective p
  refine ⟨q, ?_, ?_⟩
  · rw [hfD]
    exact (Polynomial.map_ne_zero_iff hinj).mpr hp
  · rw [hfD, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
    exact hpw

private theorem elem_alg {B : Type} [CommRing B] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of B)) {K : Type} [Field K] (θ₀ : OSh s →+* K) (a : OSh s) :
    ∃ q : B[X], q.map (θ₀.comp (algebraMap B (OSh s))) ≠ 0 ∧
      (q.map (θ₀.comp (algebraMap B (OSh s)))).eval (θ₀ a) = 0 := by
  obtain ⟨R, g, _, ψ, h, r, rfl⟩ := exists_ιR s a
  let γ : CommRingCat.of B ⟶ R := Spec.preimage g
  let : Algebra B R := γ.hom.toAlgebra
  have hgE : Etale (Spec.map γ) := by
    rw [Spec.map_preimage]
    infer_instance
  have : Algebra.Etale B R :=
    RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).1 hgE)
  have hγ : γ ≫ ιR s R g ψ h = CommRingCat.ofHom (algebraMap B (OSh s)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, P1BaseChange.specMap_algebraMap_OSh]
    exact WeilConjectures.HigherDirectImage.Sp.sigR_tc s R g ψ h
  let θ : R →+* K := θ₀.comp (ιR s R g ψ h).hom
  have hθ : θ.comp (algebraMap B R) = θ₀.comp (algebraMap B (OSh s)) := by
    ext b
    change θ₀ ((ιR s R g ψ h).hom (γ.hom b)) = θ₀ (algebraMap B (OSh s) b)
    rw [← CommRingCat.comp_apply, hγ]
    rfl
  obtain ⟨q, hq, hqr⟩ := exists_poly_of_etale (A := B) θ r
  rw [hθ] at hq hqr
  exact ⟨q, hq, hqr⟩

/-- Residue fields of a strict henselization are algebraic over the base ring -/
theorem _root_.solution {B : Type} [CommRing B] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of B)) (x : PrimeSpectrum (OSh s)) (y : x.asIdeal.ResidueField) :
    ∃ q : B[X], q.map ((algebraMap (OSh s) x.asIdeal.ResidueField).comp
        (algebraMap B (OSh s))) ≠ 0 ∧
      (q.map ((algebraMap (OSh s) x.asIdeal.ResidueField).comp
        (algebraMap B (OSh s)))).eval y = 0 := by
  obtain ⟨a', b', -, rfl⟩ := IsFractionRing.div_surjective (A := OSh s ⧸ x.asIdeal) y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
  have hfac : ∀ c : OSh s, algebraMap (OSh s ⧸ x.asIdeal) x.asIdeal.ResidueField
      (Ideal.Quotient.mk _ c) = algebraMap (OSh s) x.asIdeal.ResidueField c := fun c =>
    (IsScalarTower.algebraMap_apply (OSh s) (OSh s ⧸ x.asIdeal) x.asIdeal.ResidueField c).symm
  rw [hfac, hfac, div_eq_mul_inv]
  exact poly_mul_inv _ (elem_alg s _ a) (elem_alg s _ b)

end WeilConjectures.Etale
end

end
