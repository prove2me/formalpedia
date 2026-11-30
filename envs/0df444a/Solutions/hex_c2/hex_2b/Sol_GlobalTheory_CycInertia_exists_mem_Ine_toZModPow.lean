-- Prove2me | solution 1 for GlobalTheory.CycInertia.exists_mem_Ine_toZModPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:24:27.534171+00:00
-- url     : https://prove2.me/submissions/d965d58a-6274-443b-b3bd-4a4280c2e71f

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_14.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPrimePowAutomorphismInertialAtPrimeStatement
import Definitions.hex_57.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRatStatement
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
import Theorems.hex_45.hex_3e.Thm_GlobalTheory_CycInertia_exists_aut_pow
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_ac.hex_4d.Thm_GlobalTheory_T_cyclotomicPrimePow_automorphism_inertial_at_prime
import Theorems.hex_b0.hex_cc.Thm_GlobalTheory_T_finiteGaloisInertia_lifts_absoluteInertia_rat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CycInertial.coe_gen



set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField Polynomial
open GlobalTheory GlobalTheory.CycInertia
namespace GlobalTheory.CycInertia
theorem _root_.solution (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l : ℕ)
    [Fact l.Prime] (A : ValuationSubring Ω) (hA : A.valuation (l : Ω) < 1) (v : ℤ_[l]ˣ) (k : ℕ) :
    ∃ σ ∈ Ine (F := ℚ) A, PadicInt.toZModPow k ((cycZ ℚ Ω l σ : ℤ_[l]ˣ) : ℤ_[l]) =
      PadicInt.toZModPow k (v : ℤ_[l]) := by
  have hl : l.Prime := Fact.out
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : NeZero (l ^ k) := ⟨pow_ne_zero k hl.ne_zero⟩
  haveI : NeZero ((l : ℕ) : Ω) := ⟨by
    have h := (algebraMap ℚ Ω).injective.ne (Nat.cast_ne_zero.mpr hl.ne_zero : (l : ℚ) ≠ 0)
    simpa using h⟩
  haveI : ∀ i, HasEnoughRootsOfUnity Ω (l ^ i) := fun i => inferInstance
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (l ^ k)

  have e : (IntermediateField.adjoin ℚ {ζ}).algebra' =
      (DivisionRing.toRatAlgebra : Algebra ℚ (IntermediateField.adjoin ℚ {ζ})) :=
    Subsingleton.elim _ _
  haveI : IsCyclotomicExtension {l ^ k} ℚ (IntermediateField.adjoin ℚ {ζ}) := by
    rw [← e]
    exact hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  haveI : IsGalois ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    IsCyclotomicExtension.isGalois {l ^ k} ℚ (IntermediateField.adjoin ℚ {ζ})

  let u : (ZMod (l ^ k))ˣ :=
    Units.map (PadicInt.toZModPow k : ℤ_[l] →+* ZMod (l ^ k)).toMonoidHom v
  have hu : (u : ZMod (l ^ k)) = PadicInt.toZModPow k (v : ℤ_[l]) := rfl
  obtain ⟨τ, z, hz, hτz⟩ := exists_aut_pow (K := ℚ) (L := IntermediateField.adjoin ℚ {ζ})
    (cyclotomic.irreducible_rat (Nat.pos_of_neZero (l ^ k))) (ZMod.val_coe_unit_coprime u)
  obtain ⟨hτ₁, hτ₂⟩ := GlobalTheory.T.cyclotomicPrimePow_automorphism_inertial_at_prime Ω l k A hA ζ hζ τ
  obtain ⟨σ, hσ, hστ⟩ := GlobalTheory.T.finiteGaloisInertia_lifts_absoluteInertia_rat Ω l A hA (IntermediateField.adjoin ℚ {ζ}) τ hτ₁ hτ₂
  refine ⟨σ, hσ, ?_⟩
  have hzΩ : IsPrimitiveRoot (z : Ω) (l ^ k) := IsPrimitiveRoot.coe_submonoidClass_iff.mpr hz

  have h₁ : σ (z : Ω) = (z : Ω) ^ (PadicInt.toZModPow k
      ((cycZ ℚ Ω l σ : ℤ_[l]ˣ) : ℤ_[l])).val :=
    cyclotomicCharacter.spec l (MulSemiringAction.toRingAut (G ℚ Ω) Ω σ) (z : Ω) hzΩ.pow_eq_one
  have h₂ : σ (z : Ω) = (z : Ω) ^ (u : ZMod (l ^ k)).val := by
    rw [hστ z, hτz]
    simp
  rw [← hu]
  apply ZMod.val_injective
  exact hzΩ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (h₁.symm.trans h₂)
end GlobalTheory.CycInertia
