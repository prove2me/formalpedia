-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.bijective_mapHom_of_isLE_isGE
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:24.096095+00:00
-- url     : https://prove2.me/submissions/98ec90a1-df41-4d46-9e9d-1e66f41faa19

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Definitions.hex_47.hex_16.Def_WeilConjectures_TraceFormula_ProjDevissageGE

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.bijective_mapHom_of_isLE_isGE`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Proj

section Pointwise

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [Preadditive 𝒞] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒞] [Pretriangulated 𝒟]
  (Φ : 𝒞 ⥤ 𝒟) [Φ.CommShift ℤ] [Φ.IsTriangulated]

end Pointwise

section BoundedBelow

open DerivedCategory

variable {𝒜 ℬ : Type*}
  [Category* 𝒜]
  [Abelian 𝒜]
  [HasDerivedCategory 𝒜]
  [Category* ℬ]
  [Abelian ℬ]
  [HasDerivedCategory ℬ]
  (Φ : DerivedCategory 𝒜 ⥤ DerivedCategory ℬ)
  [Φ.CommShift ℤ]
  [Φ.IsTriangulated]
  (V : DerivedCategory 𝒜)

/-- Maps out of a bounded-above object below the range -/
theorem _root_.solution
    (hΦ : ∀ (X : DerivedCategory 𝒜) (b : ℤ), X.IsGE b → (Φ.obj X).IsGE b)
    [V.IsLE 0] (hV : (Φ.obj V).IsLE 0) (n k b : ℤ) (Y : DerivedCategory 𝒜) [Y.IsGE b]
    (h : k - n < b) : Function.Bijective (mapHom Φ (V⟦n⟧) (Y⟦k⟧)) := by
  have : (V⟦n⟧).IsLE (-n) := TStructure.t.isLE_shift V 0 n (-n)
  have : (Y⟦k⟧).IsGE (b - k) := TStructure.t.isGE_shift Y b k (b - k)
  have : (Φ.obj V).IsLE 0 := hV
  have : (Φ.obj Y).IsGE b := hΦ Y b inferInstance
  have : ((Φ.obj V)⟦n⟧).IsLE (-n) := TStructure.t.isLE_shift (Φ.obj V) 0 n (-n)
  have : ((Φ.obj Y)⟦k⟧).IsGE (b - k) := TStructure.t.isGE_shift (Φ.obj Y) b k (b - k)
  have : (Φ.obj (V⟦n⟧)).IsLE (-n) :=
    TStructure.t.isLE_of_iso (X := (Φ.obj V)⟦n⟧) ((Φ.commShiftIso n).app V).symm (-n)
  have : (Φ.obj (Y⟦k⟧)).IsGE (b - k) :=
    TStructure.t.isGE_of_iso (X := (Φ.obj Y)⟦k⟧) ((Φ.commShiftIso k).app Y).symm (b - k)
  exact bijective_mapHom_of_subsingleton Φ
    (subsingleton_hom_of_isLE_of_isGE _ _ (-n) (b - k) (by omega))
    (subsingleton_hom_of_isLE_of_isGE _ _ (-n) (b - k) (by omega))

end BoundedBelow

end WeilConjectures.TraceFormula.Proj

end
