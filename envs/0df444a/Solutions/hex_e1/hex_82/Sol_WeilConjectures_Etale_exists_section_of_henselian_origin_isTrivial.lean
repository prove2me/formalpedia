-- Prove2me | solution 1 for WeilConjectures.Etale.exists_section_of_henselian_origin_isTrivial
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:08:59.392259+00:00
-- url     : https://prove2.me/submissions/0badf4a5-d637-49b9-b8b5-5eed02909f9d

import Mathlib
import Theorems.hex_33.hex_92.Thm_WeilConjectures_Etale_finiteEtale_isTrivial_of_henselian_origin_isTrivial
import Theorems.hex_5f.hex_63.Thm_WeilConjectures_Etale_nontrivial_Gamma_of_nonempty

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_section_of_henselian_origin_isTrivial`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private etaleProperty etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux1 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux2 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux3 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux4 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

variable {A C : Type u} [CommRing A] [CommRing C]

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale TensorProduct
open WeilConjectures.Etale.FormalCoverTrivializations WeilConjectures.Etale.PuncturedSectionAlgebra

namespace WeilConjectures.Etale

/-- A finite étale cover of $V'$ trivial at level zero has a section -/
theorem _root_.solution
    (A : Type) [CommRing A] [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V)
    {Vprime : Scheme.{0}} [Nonempty Vprime] (π : Vprime ⟶ (originalOpen A V).toScheme)
    [IsFinite π] [Etale π] (r : ℕ)
    (h0 : Nonempty ((smallEtaleBaseChange (pullback.fst (originalOpen A V).ι
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (Polynomial.henselianPowerIdeal A (0 + 1))))))).obj
        (MorphismProperty.Over.mk ⊤ π inferInstance) ≅ splitObject (originalLevel A V 0) r)) :
    ∃ s : (originalOpen A V).toScheme ⟶ Vprime, s ≫ π = 𝟙 _ := by
  letI : Algebra (Polynomial.henselianOrigin A) Γ(Vprime, ⊤) :=
    (sectionRingMap (π ≫ (originalOpen A V).ι)).toAlgebra
  obtain ⟨⟨N, ⟨e⟩⟩, hpb⟩ := finiteEtale_isTrivial_of_henselian_origin_isTrivial A V hV π r h0
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      haveI := WeilConjectures.Etale.nontrivial_Gamma_of_nonempty Vprime
      exact absurd (e.injective (Subsingleton.elim _ _)) zero_ne_one
    · exact hN
  let ψ : Γ(Vprime, ⊤) →+* Polynomial.henselianOrigin A :=
    (Pi.evalRingHom (fun _ : Fin N ↦ Polynomial.henselianOrigin A) ⟨0, hN⟩).comp
      e.toRingEquiv.toRingHom
  have hψ : ψ.comp (sectionRingMap (π ≫ (originalOpen A V).ι)) = RingHom.id _ := by
    ext x
    change e (algebraMap (Polynomial.henselianOrigin A) Γ(Vprime, ⊤) x) ⟨0, hN⟩ = x
    rw [e.commutes]
    rfl
  let σ : Spec (.of (Polynomial.henselianOrigin A)) ⟶ Spec Γ(Vprime, ⊤) :=
    Spec.map (CommRingCat.ofHom ψ)
  have hσ : σ ≫ sectionCoverMap (π ≫ (originalOpen A V).ι) = 𝟙 _ := by
    rw [sectionCoverMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ, CommRingCat.ofHom_id,
      Spec.map_id]
  refine ⟨hpb.lift ((originalOpen A V).ι ≫ σ) (𝟙 _) ?_, hpb.lift_snd _ _ _⟩
  rw [Category.assoc, hσ, Category.comp_id, Category.id_comp]

end WeilConjectures.Etale
end

end
