-- Prove2me | solution 1 for WeilConjectures.Etale.exists_formalSections
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:17.568974+00:00
-- url     : https://prove2.me/submissions/34c6e31e-31a2-4e3f-9f6b-f5841f26c70b

import Mathlib
import Theorems.hex_79.hex_fc.Thm_WeilConjectures_Etale_exists_formalSectionMaps
import Theorems.hex_0d.hex_58.Thm_WeilConjectures_Etale_levelSection_hom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_formalSections`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale.FormalCoverTrivializations WeilConjectures.Etale.PuncturedSectionAlgebra

namespace WeilConjectures.Etale

variable {A : Type} [CommRing A]

/-- Compatible trivializations give sections of $E\to U$ -/
theorem _root_.solution (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale)
    (r : ℕ) (e : ∀ m, Trivialization U E r m)
    (he : ∀ (m n : ℕ) (h : m ≤ n), restrictTrivialization U E r h (e n) = e m)
    (hθ : ∀ m, Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of (powerQuotient A m))).inv ≫
      (levelQuotientProjection U m).appTop))
    (hcart : IsPullback E.left.toSpecΓ E.hom (sectionCoverMap (E.hom ≫ U.ι)) U.ι) :
    ∃ σ : Fin r → (U.toScheme ⟶ E.left),
      (∀ i, σ i ≫ E.hom = 𝟙 _) ∧ ∀ i, levelInclusion U 0 ≫ σ i = levelSection U E r 0 (e 0) i := by
  obtain ⟨ψ, hψS, hψ⟩ := exists_formalSectionMaps U E r e he hθ
  have hw : ∀ i, (U.ι ≫ Spec.map (CommRingCat.ofHom (ψ i))) ≫ sectionCoverMap (E.hom ≫ U.ι) =
      𝟙 U.toScheme ≫ U.ι := by
    intro i
    have : CommRingCat.ofHom (sectionRingMap (E.hom ≫ U.ι)) ≫ CommRingCat.ofHom (ψ i) = 𝟙 _ := by
      exact CommRingCat.hom_ext (RingHom.ext fun s ↦ hψS i s)
    rw [Category.assoc, sectionCoverMap, ← Spec.map_comp, this, Spec.map_id, Category.comp_id,
      Category.id_comp]
  refine ⟨fun i ↦ hcart.lift _ _ (hw i), fun i ↦ hcart.lift_snd _ _ _, fun i ↦ ?_⟩
  apply hcart.hom_ext
  · have hring : (levelSection U E r 0 (e 0) i).appTop = CommRingCat.ofHom (ψ i) ≫
        CommRingCat.ofHom (Ideal.Quotient.mk (powerIdeal A 0)) ≫
          (Scheme.ΓSpecIso (CommRingCat.of (powerQuotient A 0))).inv ≫
            (levelQuotientProjection U 0).appTop :=
      CommRingCat.hom_ext (RingHom.ext fun b ↦ (hψ 0 i b).symm)
    have hlev : levelInclusion U 0 ≫ U.ι = levelQuotientProjection U 0 ≫ quotientInclusion (A := A) 0 :=
      pullback.condition
    rw [Category.assoc, hcart.lift_fst, ← Category.assoc, hlev, Scheme.toSpecΓ_naturality, hring,
      Spec.map_comp, Spec.map_comp, Spec.map_comp]
    simp only [Category.assoc]
    rw [← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv_assoc]
  · rw [Category.assoc, hcart.lift_snd, Category.comp_id, levelSection_hom]

end WeilConjectures.Etale
end

end
