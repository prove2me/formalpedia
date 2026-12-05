-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.exists_normal_local_dominating
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:52:08.743405+00:00
-- url     : https://prove2.me/submissions/258e4f38-7ec5-4438-8c6e-b35385d7d488

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.exists_normal_local_dominating`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.HigherDirectImage.Curve

open IsLocalRing

/-- Integrally closed local domains dominating a local ring -/
theorem _root_.solution {O : Type} [CommRing O] [IsLocalRing O]
    {L : Type} [Field L] (ρ : O →+* L)
    (halg : ∀ x : L, ∃ q : Polynomial O, q.map ρ ≠ 0 ∧ (q.map ρ).eval x = 0) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsIntegrallyClosed B) (_ : IsLocalRing B)
      (_ : Algebra O B) (_ : Algebra B L) (_ : IsFractionRing B L),
      IsLocalHom (algebraMap O B) ∧ (algebraMap B L).comp (algebraMap O B) = ρ ∧
      ∃ ψ : IsLocalRing.ResidueField B →+* AlgebraicClosure (IsLocalRing.ResidueField O),
        ψ.comp ((IsLocalRing.residue B).comp (algebraMap O B)) =
          (algebraMap _ _).comp (IsLocalRing.residue O) := by

  let : Algebra O L := ρ.toAlgebra
  let B₀ : Subring L := ρ.range
  let : Algebra O B₀ := ρ.rangeRestrict.toAlgebra
  have : IsScalarTower O B₀ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hsurj : Function.Surjective (algebraMap O B₀) := ρ.rangeRestrict_surjective
  have : IsLocalHom (algebraMap O B₀) := IsLocalHom.of_surjective _ hsurj
  have : IsLocalRing B₀ := IsLocalRing.of_surjective (algebraMap O B₀) hsurj
  have : Algebra.IsIntegral O B₀ := Algebra.IsIntegral.of_surjective (Algebra.ofId O B₀) hsurj
  have hinj : ∀ x : B₀, algebraMap B₀ L x = 0 → x = 0 := fun x hx => Subtype.ext hx
  have : Algebra.IsAlgebraic B₀ L := by
    refine ⟨fun x => ?_⟩
    obtain ⟨q, hq, hx⟩ := halg x
    refine ⟨q.map (algebraMap O B₀), ?_, ?_⟩
    · intro h
      apply hq
      have : (q.map (algebraMap O B₀)).map (algebraMap B₀ L) = q.map ρ := by
        rw [Polynomial.map_map]; rfl
      rw [← this, h, Polynomial.map_zero]
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      rw [Polynomial.eval_map] at hx
      exact hx

  let B' : Subalgebra B₀ L := integralClosure B₀ L
  have : IsFractionRing B' L := integralClosure.isFractionRing_of_algebraic hinj
  have : IsIntegrallyClosed B' := (isIntegrallyClosed_iff_isIntegrallyClosedIn L).mpr
    (inferInstanceAs (IsIntegrallyClosedIn (integralClosure B₀ L) L))
  obtain ⟨𝔪', h𝔪'⟩ := Ideal.exists_maximal B'
  have hunder : 𝔪'.under B₀ = maximalIdeal B₀ :=
    IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under B₀ 𝔪')
  have hS : 𝔪'.primeCompl ≤ nonZeroDivisors B' := Ideal.primeCompl_le_nonZeroDivisors 𝔪'

  let B : Subalgebra B' L := Localization.subalgebra.ofField L 𝔪'.primeCompl hS
  have : IsLocalization.AtPrime B 𝔪' :=
    Localization.subalgebra.isLocalization_ofField L 𝔪'.primeCompl hS
  have : IsLocalRing B := IsLocalization.AtPrime.isLocalRing B 𝔪'
  have : IsIntegrallyClosed B :=
    isIntegrallyClosed_of_isLocalization (R := B') B 𝔪'.primeCompl hS

  have hB₀B : IsLocalHom (algebraMap B₀ B) := by
    refine ((local_hom_TFAE (algebraMap B₀ B)).out 0 4).mpr ?_
    rw [IsScalarTower.algebraMap_eq B₀ B' B, ← Ideal.comap_comap]
    have h1 : (maximalIdeal B).comap (algebraMap B' B) = 𝔪' :=
      IsLocalization.AtPrime.under_maximalIdeal B 𝔪'
    rw [h1]
    exact hunder
  have hOB : IsLocalHom (algebraMap O B) := by
    rw [IsScalarTower.algebraMap_eq O B₀ B]
    infer_instance
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hOB, ?_, ?_⟩
  · ext a; rfl

  have hint : ∀ c : B', IsIntegral (ResidueField O) (residue B (algebraMap B' B c)) := by
    intro c
    have hc : IsIntegral O (c : L) := isIntegral_trans (R := O) (A := B₀) _ c.2
    have hc' : IsIntegral O c :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom O B' L) Subtype.val_injective).mp hc
    exact hc'.map_of_comp_eq (residue O) ((residue B).comp (algebraMap B' B))
      (RingHom.ext fun _ => rfl)
  have : Algebra.IsAlgebraic (ResidueField O) (ResidueField B) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨b, rfl⟩ := residue_surjective z
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔪'.primeCompl b
    have hinv : residue B (IsLocalization.mk' B (1 : B') s) =
        (residue B (algebraMap B' B s))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, IsLocalization.mk'_spec, map_one, map_one]
    rw [IsLocalization.mk'_eq_mul_mk'_one, map_mul, hinv]
    exact ((hint a).mul (hint s).inv).isAlgebraic
  have : Module.IsTorsionFree (ResidueField O) (ResidueField B) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (algebraMap (ResidueField O) (ResidueField B)).injective
  let φ : ResidueField B →ₐ[ResidueField O] AlgebraicClosure (ResidueField O) :=
    IsAlgClosed.lift
  refine ⟨φ.toRingHom, RingHom.ext fun a => ?_⟩
  exact φ.commutes (residue O a)

end WeilConjectures.HigherDirectImage.Curve
end

end
