-- Prove2me | solution 1 for WeilConjectures.Etale.ProLim.exists_standardEtale_nbhd
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:51.822162+00:00
-- url     : https://prove2.me/submissions/a03e38b4-4826-46f8-881a-360cc0f3f5a1

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ProLim.exists_standardEtale_nbhd`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

universe u

/-- Étale algebras are locally standard étale -/
theorem _root_.solution {A R : Type u} [CommRing A] [CommRing R] (φ : A →+* R)
    (hφ : φ.Etale) (q : Ideal R) [q.IsPrime] :
    ∃ (P : StandardEtalePair A) (β : R →+* P.Ring), β.comp φ = algebraMap A P.Ring ∧
      ∃ 𝔭 : Ideal P.Ring, 𝔭.IsPrime ∧ 𝔭.comap β = q := by
  algebraize [φ]
  have : Algebra.IsEtaleAt A q := inferInstance
  obtain ⟨g, hgq, hst⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) q
  let Pr := hst.nonempty_standardEtalePresentation.some
  refine ⟨Pr.P, Pr.equivRing.toRingHom.comp (algebraMap R _), ?_, ?_⟩
  · ext a
    change Pr.equivRing (algebraMap R _ (algebraMap A R a)) = _
    rw [← IsScalarTower.algebraMap_apply A R (Localization.Away g)]
    exact Pr.equivRing.commutes a
  · have : (⟨q, ‹_›⟩ : PrimeSpectrum R) ∈ Set.range (PrimeSpectrum.comap
        (algebraMap R (Localization.Away g))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g]
      exact hgq
    obtain ⟨𝔮, h𝔮⟩ := this
    refine ⟨𝔮.asIdeal.comap Pr.equivRing.symm.toRingHom, Ideal.comap_isPrime _ _, ?_⟩
    rw [Ideal.comap_comap]
    have : (Pr.equivRing.symm.toRingHom.comp (Pr.equivRing.toRingHom.comp
        (algebraMap R (Localization.Away g)))) = algebraMap R _ := by
      ext x; simp
    rw [this]
    exact congrArg PrimeSpectrum.asIdeal h𝔮

section Scheme

variable {I : Type u}
  [Category.{u} I]
  {D : I ⥤ Scheme.{u}}
  [∀ i, IsAffine (D.obj i)]
  (c : Cone D)
  [IsAffine c.pt]

variable (P : StandardEtalePair Γ(c.pt, ⊤))

end Scheme

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ i, IsAffine (D.obj i)] {c : Cone D}

end WeilConjectures.Etale.ProLim
end

end
