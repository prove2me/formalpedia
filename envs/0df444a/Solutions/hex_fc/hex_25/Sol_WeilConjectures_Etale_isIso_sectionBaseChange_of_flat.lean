-- Prove2me | solution 1 for WeilConjectures.Etale.isIso_sectionBaseChange_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:56.487003+00:00
-- url     : https://prove2.me/submissions/61cb9533-3e85-4da8-a000-a2cce0c106c3

import Mathlib
import Definitions.hex_f7.hex_8d.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_PuncturedFiniteEtaleSectionAlgebra
import Theorems.hex_a8.hex_1c.Thm_WeilConjectures_Etale_appLE_top_top

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isIso_sectionBaseChange_of_flat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale.PuncturedSectionAlgebra

namespace WeilConjectures.Etale

/-- Sections commute with flat base change -/
theorem _root_.solution {R : Type} [CommRing R] {V' T : Scheme.{0}}
    (f : V' ⟶ Spec (.of R)) [CompactSpace V'] [QuasiSeparatedSpace V']
    (g : T ⟶ Spec (.of R)) [Flat g] (W : T.affineOpens) :
    IsIso (sectionBaseChange f (W.1.ι ≫ g)) := by
  let g' := W.1.ι ≫ g
  haveI : IsAffine W.1.toScheme := W.2
  have H := IsPullback.of_hasPullback f g'
  have key := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H
    (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤) (by simp) (by simp) (by simp)
    (isAffineOpen_top _) (isAffineOpen_top _) isCompact_univ isQuasiSeparated_univ
  have hP := (isIso_pushoutSection_iff H (by simp) (by simp) (by simp)).1 key
  have hP' : IsPushout (CommRingCat.ofHom (sectionRingMap f))
      (CommRingCat.ofHom (sectionRingMap g')) (pullback.fst f g').appTop
      (pullback.snd f g').appTop :=
    hP.of_iso (Scheme.ΓSpecIso (CommRingCat.of R)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [sectionRingMap] <;> exact appLE_top_top _ _)
      (by simp [sectionRingMap] <;> exact appLE_top_top _ _)
      (by simp <;> exact appLE_top_top _ _) (by simp <;> exact appLE_top_top _ _)
  exact inferInstanceAs (IsIso hP'.isoPushout.inv)

end WeilConjectures.Etale
end

end
