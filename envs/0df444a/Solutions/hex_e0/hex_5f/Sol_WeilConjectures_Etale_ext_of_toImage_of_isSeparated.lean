-- Prove2me | solution 1 for WeilConjectures.Etale.ext_of_toImage_of_isSeparated
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:05.500427+00:00
-- url     : https://prove2.me/submissions/970152f2-5f03-417b-a759-6f6465f4de81

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ext_of_toImage_of_isSeparated`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale

/-- Morphisms out of a scheme-theoretic image agreeing on the source and over a separated target are equal -/
theorem _root_.solution {X Y Z W : Scheme.{0}} (i : X ⟶ Y) [QuasiCompact i]
    {f g : i.image ⟶ Z} (s : Z ⟶ W) [IsSeparated s] (hs : f ≫ s = g ≫ s)
    (h : i.toImage ≫ f = i.toImage ≫ g) : f = g := by
  let X' : Over W := Over.mk (f ≫ s)
  let Y' : Over W := Over.mk s
  let U' : Over W := Over.mk (i.toImage ≫ f ≫ s)
  let f' : X' ⟶ Y' := Over.homMk f
  let g' : X' ⟶ Y' := Over.homMk g
  let ι' : U' ⟶ X' := Over.homMk i.toImage
  have : IsSeparated Y'.hom := ‹_›
  let e := (equalizer.ι f' g').left
  let t := (equalizer.lift (f := f') (g := g') ι' (by ext1; exact h)).left
  have ht : t ≫ e = i.toImage := by
    rw [← Over.comp_left, equalizer.lift_ι]; rfl
  have hker : (e ≫ i.imageι).ker = i.imageι.ker := by
    refine le_antisymm ?_ (Scheme.Hom.le_ker_comp _ _)
    have hi : t ≫ e ≫ i.imageι = i := by
      rw [← Category.assoc, ht, Scheme.Hom.toImage_imageι]
    calc (e ≫ i.imageι).ker ≤ (t ≫ e ≫ i.imageι).ker := Scheme.Hom.le_ker_comp _ _
      _ = i.ker := by rw [hi]
      _ = i.imageι.ker := (Scheme.IdealSheafData.ker_subschemeι _).symm
  have : IsIso e := IsClosedImmersion.isIso_of_ker_eq (e ≫ i.imageι) i.imageι e rfl hker
  rw [← cancel_epi e]
  exact congr($(equalizer.condition f' g').left)

end WeilConjectures.Etale
end

end
