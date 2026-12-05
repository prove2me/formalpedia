-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.FundSucc.LerayNat.compIso_naturality
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:08:49.334783+00:00
-- url     : https://prove2.me/submissions/1d543ab7-8b0f-4234-a500-8a17003406f9

import Mathlib
import Definitions.hex_7f.hex_9f.Def_WeilConjectures_PoincareDuality_FundSuccLerayNat
import Definitions.hex_4e.hex_34.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidLerayHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.FundSucc.LerayNat.compIso_naturality`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.FundSucc.LerayNat

universe u

section Site

variable {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  {J : GrothendieckTopology C} [HasSheafify J Ab.{u + 1}]
  (J' : GrothendieckTopology C') [HasSheafify J' Ab.{u + 1}]
  (Φ : C' ⥤ C) [Φ.IsContinuous J' J]
  {G G' : Sheaf J Ab.{u + 1}} {α : G ⟶ G'}
  {R : InjectiveResolution G} {R' : InjectiveResolution G'}
  (φ : InjectiveResolution.Hom R R' α) (n : ℕ)



end Site

section Site

variable {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  {J : GrothendieckTopology C} [HasSheafify J Ab.{u + 1}]
  (J' : GrothendieckTopology C') [HasSheafify J' Ab.{u + 1}]
  (Φ : C' ⥤ C) [Φ.IsContinuous J' J]
  [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {G G' : Sheaf J Ab.{u + 1}} {α : G ⟶ G'}
  {R : InjectiveResolution G} {R' : InjectiveResolution G'}
  (φ : InjectiveResolution.Hom R R' α) (n : ℕ)



end Site

section Site

variable {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  {J : GrothendieckTopology C} [HasSheafify J Ab.{u + 1}]
  (J' : GrothendieckTopology C') [HasSheafify J' Ab.{u + 1}]
  (Φ : C' ⥤ C) [Φ.IsContinuous J' J]
  [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {G G' : Sheaf J Ab.{u + 1}} {α : G ⟶ G'}
  {R : InjectiveResolution G} {R' : InjectiveResolution G'}
  (φ : InjectiveResolution.Hom R R' α) (n : ℕ)



end Site

section Comp

open WeilConjectures.P1Proper WeilConjectures.TraceFormula.Finiteness

variable {Y X W : Scheme.{0}} (f : Y ⟶ X) (g : X ⟶ W) [IsFinite g]

/-- Naturality of the composite identification -/
theorem _root_.solution {N N' : SmallEtaleAbelianSheaf Y} (α : N ⟶ N') (n : ℕ) :
    (higherDirectImage (f ≫ g) (n + 1)).map α ≫ (higherDirectImageCompIso f g N' (n + 1)).hom =
      (higherDirectImageCompIso f g N (n + 1)).hom ≫
        (smallEtalePushforward g).map ((higherDirectImage f (n + 1)).map α) := by
  let R := injectiveResolution N
  let R' := injectiveResolution N'
  let φ : InjectiveResolution.Hom R R' α := descHom α
  let a := higherDirectImageIsoHomology (f ≫ g) R n
  let a' := higherDirectImageIsoHomology (f ≫ g) R' n
  let b := higherDirectImageIsoHomology f R n
  let b' := higherDirectImageIsoHomology f R' n
  let e := NatIso.mapHomologicalComplex (smallEtalePushforwardComp f g) (ComplexShape.up ℕ)
  let hE := HomologicalComplex.homologyMap (e.inv.app R.cocomplex) (n + 1)
  let hE' := HomologicalComplex.homologyMap (e.inv.app R'.cocomplex) (n + 1)
  let x := homologyMapExactIso (smallEtalePushforward g)
    (((smallEtalePushforward f).mapHomologicalComplex _).obj R.cocomplex) (n + 1)
  let x' := homologyMapExactIso (smallEtalePushforward g)
    (((smallEtalePushforward f).mapHomologicalComplex _).obj R'.cocomplex) (n + 1)
  let h₂ := HomologicalComplex.homologyMap
    (((smallEtalePushforward (f ≫ g)).mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) (n + 1)
  let h₃ := HomologicalComplex.homologyMap
    (((smallEtalePushforward f ⋙ smallEtalePushforward g).mapHomologicalComplex
      (ComplexShape.up ℕ)).map φ.hom) (n + 1)
  let hf := HomologicalComplex.homologyMap
    (((smallEtalePushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) (n + 1)
  let r₁ := (higherDirectImage (f ≫ g) (n + 1)).map α
  let r := (higherDirectImage f (n + 1)).map α
  have ha : r₁ ≫ a'.hom = a.hom ≫ h₂ := higherDirectImageIsoHomology_naturality (f ≫ g) φ n
  have hb : r ≫ b'.hom = b.hom ≫ hf := higherDirectImageIsoHomology_naturality f φ n
  have hb' : b.inv ≫ r = hf ≫ b'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have he : h₂ ≫ hE' = hE ≫ h₃ := by
    have := congrArg (fun k ↦ HomologicalComplex.homologyMap k (n + 1)) (e.inv.naturality φ.hom)
    simp only [HomologicalComplex.homologyMap_comp] at this
    exact this
  have hx : h₃ ≫ x'.hom = x.hom ≫ (smallEtalePushforward g).map hf :=
    homologyMapExactIso_naturality (smallEtalePushforward g)
      (((smallEtalePushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) (n + 1)
  have hg : (smallEtalePushforward g).map b.inv ≫ (smallEtalePushforward g).map r =
      (smallEtalePushforward g).map hf ≫ (smallEtalePushforward g).map b'.inv := by
    rw [← Functor.map_comp, hb', Functor.map_comp]
  change r₁ ≫ (a'.hom ≫ hE' ≫ x'.hom ≫ (smallEtalePushforward g).map b'.inv) =
    (a.hom ≫ hE ≫ x.hom ≫ (smallEtalePushforward g).map b.inv) ≫ (smallEtalePushforward g).map r
  calc r₁ ≫ (a'.hom ≫ hE' ≫ x'.hom ≫ (smallEtalePushforward g).map b'.inv)
      = (r₁ ≫ a'.hom) ≫ hE' ≫ x'.hom ≫ (smallEtalePushforward g).map b'.inv :=
        (Category.assoc _ _ _).symm
    _ = (a.hom ≫ h₂) ≫ hE' ≫ x'.hom ≫ (smallEtalePushforward g).map b'.inv :=
        congrArg (fun k ↦ k ≫ hE' ≫ x'.hom ≫ (smallEtalePushforward g).map b'.inv) ha
    _ = a.hom ≫ (h₂ ≫ hE') ≫ x'.hom ≫ (smallEtalePushforward g).map b'.inv :=
        (Category.assoc _ _ _).trans (congrArg (a.hom ≫ ·) (Category.assoc _ _ _).symm)
    _ = a.hom ≫ (hE ≫ h₃) ≫ x'.hom ≫ (smallEtalePushforward g).map b'.inv :=
        congrArg (fun k ↦ a.hom ≫ k ≫ x'.hom ≫ (smallEtalePushforward g).map b'.inv) he
    _ = a.hom ≫ hE ≫ (h₃ ≫ x'.hom) ≫ (smallEtalePushforward g).map b'.inv :=
        congrArg (a.hom ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (hE ≫ ·) (Category.assoc _ _ _).symm))
    _ = a.hom ≫ hE ≫ (x.hom ≫ (smallEtalePushforward g).map hf) ≫
          (smallEtalePushforward g).map b'.inv :=
        congrArg (fun k ↦ a.hom ≫ hE ≫ k ≫ (smallEtalePushforward g).map b'.inv) hx
    _ = a.hom ≫ hE ≫ x.hom ≫ ((smallEtalePushforward g).map hf ≫
          (smallEtalePushforward g).map b'.inv) :=
        congrArg (fun k ↦ a.hom ≫ hE ≫ k) (Category.assoc _ _ _)
    _ = a.hom ≫ hE ≫ x.hom ≫ ((smallEtalePushforward g).map b.inv ≫
          (smallEtalePushforward g).map r) :=
        congrArg (fun k ↦ a.hom ≫ hE ≫ x.hom ≫ k) hg.symm
    _ = (a.hom ≫ hE ≫ x.hom ≫ (smallEtalePushforward g).map b.inv) ≫
          (smallEtalePushforward g).map r :=
        (congrArg (fun k ↦ a.hom ≫ hE ≫ k) (Category.assoc _ _ _).symm).trans
          ((congrArg (a.hom ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)

end Comp

end WeilConjectures.PoincareDuality.FundSucc.LerayNat
end

end
