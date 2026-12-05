-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.finite_integralClosure_of_isDomain_of_faithful
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:52:17.565085+00:00
-- url     : https://prove2.me/submissions/39991402-6aa0-4473-bc5d-8572bc0a552e

import Mathlib
import Theorems.hex_fd.hex_a0.Thm_WeilConjectures_TraceFormula_Finiteness_finiteDimensional_algebraicClosure_of_essFiniteType
import Theorems.hex_9a.hex_74.Thm_IsIntegralClosure_finite_of_finiteType

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.finite_integralClosure_of_isDomain_of_faithful`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.TraceFormula.Finiteness

variable (k : Type) [Field k]

section Domain

attribute [local instance] FractionRing.liftAlgebra

/-- Finiteness of integral closures of finite type domains -/
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] (S : Type) [CommRing S] [IsDomain S] [Algebra R S]
    [FaithfulSMul R S] [Algebra.FiniteType R S] :
    Module.Finite R (integralClosure R S) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  let L := FractionRing S
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr <| by
    rw [IsScalarTower.algebraMap_eq R S L]
    exact (IsFractionRing.injective S L).comp (FaithfulSMul.algebraMap_injective R S)
  have : Algebra.EssFiniteType S L := .of_isLocalization L (nonZeroDivisors S)
  have : Algebra.EssFiniteType R L := .comp R S L
  have : Algebra.EssFiniteType (FractionRing R) L := .of_comp R _ L
  have : FiniteDimensional (FractionRing R) (algebraicClosure (FractionRing R) L) :=
    finiteDimensional_algebraicClosure_of_essFiniteType _ _
  have hC : Module.Finite R (integralClosure R (algebraicClosure (FractionRing R) L)) :=
    IsIntegralClosure.finite_of_finiteType k R (FractionRing R)
      (algebraicClosure (FractionRing R) L) (integralClosure R (algebraicClosure (FractionRing R) L))
  have : IsScalarTower R (algebraicClosure (FractionRing R) L) L :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      (by simp [Algebra.algebraMap_eq_smul_one] :
        ((algebraMap R (algebraicClosure (FractionRing R) L) r :
          algebraicClosure (FractionRing R) L) : L) = algebraMap R L r).symm
  have hmem : ∀ x : integralClosure R S,
      algebraMap S L x ∈ algebraicClosure (FractionRing R) L := fun x ↦ by
    rw [mem_algebraicClosure_iff]
    have h1 : IsIntegral R (algebraMap S L x) := by
      have := x.2.map (IsScalarTower.toAlgHom R S L)
      simpa using this
    exact (h1.tower_top (A := FractionRing R)).isAlgebraic
  let ψ : integralClosure R S →ₗ[R] integralClosure R (algebraicClosure (FractionRing R) L) :=
    { toFun := fun x ↦ ⟨⟨algebraMap S L x, hmem x⟩, by
        have h1 : IsIntegral R (algebraMap S L x) := by
          have := x.2.map (IsScalarTower.toAlgHom R S L)
          simpa using this
        exact (isIntegral_algHom_iff
          (IsScalarTower.toAlgHom R (algebraicClosure (FractionRing R) L) L)
          Subtype.val_injective).mp h1⟩
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun r x ↦ by
        ext
        simp only [SetLike.val_smul, IntermediateField.coe_smul,
          RingHom.id_apply]
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R S L, Algebra.smul_def] }
  have hψ : Function.Injective ψ := fun x y h ↦ by
    have h' : (((ψ x : algebraicClosure (FractionRing R) L)) : L) =
        ((ψ y : algebraicClosure (FractionRing R) L) : L) := by rw [h]
    exact Subtype.ext (IsFractionRing.injective S L h')
  exact Module.Finite.of_injective ψ hψ

end Domain

end WeilConjectures.TraceFormula.Finiteness
end

end
