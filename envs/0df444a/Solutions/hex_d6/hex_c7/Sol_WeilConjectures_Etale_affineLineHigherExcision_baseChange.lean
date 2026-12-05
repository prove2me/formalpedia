-- Prove2me | solution 1 for WeilConjectures.Etale.affineLineHigherExcision_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:51:15.18129+00:00
-- url     : https://prove2.me/submissions/61266ea7-3ae8-49ae-92f4-c9b1a2d2b7a4

import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange
import Definitions.hex_e5.hex_ba.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionPullback
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk
import Theorems.hex_41.hex_05.Thm_WeilConjectures_Etale_TraceFlat_supportCounitTransport
import Theorems.hex_27.hex_7e.Thm_WeilConjectures_CurveTrace_Trace_IteratedBaseChange_smallEtalePushforwardComp_assoc
import Theorems.hex_6d.hex_63.Thm_WeilConjectures_Etale_affineLineHigherExcision_hom_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.affineLineHigherExcision_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

lemma pullbackCongr_constIso {A B : Scheme.{0}} {f g : A ⟶ B} (h : f = g) (M : Ab.{1}) :
    (pullbackCongr h).hom.app (const B M) ≫ (constIso g M).hom = (constIso f M).hom := by
  subst h
  simp [pullbackCongr]

variable {Z X Y Z₂ : Scheme.{0}} (i : Z ⟶ X) (σ : Y ⟶ X) (i₂ : Z₂ ⟶ Y) (τ : Z₂ ⟶ Z)
  (hsq : i₂ ≫ σ = τ ≫ i)

lemma sqPullIso_hom : (sqPullIso i σ i₂ τ hsq).hom = (smallEtalePullbackComp τ i).inv ≫
    (pullbackCongr hsq.symm).hom ≫ (smallEtalePullbackComp i₂ σ).hom := rfl

lemma sqPullIso_hom_app_aux (F : SmallEtaleAbelianSheaf X) : (sqPullIso i σ i₂ τ hsq).hom.app F =
    (smallEtalePullbackComp τ i).inv.app F ≫
      ((pullbackCongr hsq.symm).hom ≫ (smallEtalePullbackComp i₂ σ).hom).app F := by
  rw [sqPullIso_hom]; rfl

lemma sqPullIso_hom_app (F : SmallEtaleAbelianSheaf X) : (sqPullIso i σ i₂ τ hsq).hom.app F =
    (smallEtalePullbackComp τ i).inv.app F ≫ (pullbackCongr hsq.symm).hom.app F ≫
      (smallEtalePullbackComp i₂ σ).hom.app F := by
  rw [sqPullIso_hom_app_aux, NatTrans.comp_app]

lemma sqPullIso_const (M : Ab.{1}) :
    (sqPullIso i σ i₂ τ hsq).hom.app (const X M) ≫ (smallEtalePullback i₂).map (constIso σ M).hom ≫
        (constIso i₂ M).hom =
      (smallEtalePullback τ).map (constIso i M).hom ≫ (constIso τ M).hom := by
  have h₁ : (smallEtalePullbackComp i₂ σ).hom.app (const X M) ≫
      (smallEtalePullback i₂).map (constIso σ M).hom ≫ (constIso i₂ M).hom =
        (constIso (i₂ ≫ σ) M).hom := by
    rw [← constIso_comp_hom σ i₂ M, Iso.hom_inv_id_app_assoc]
  rw [sqPullIso_hom_app, Category.assoc, Category.assoc, h₁, pullbackCongr_constIso hsq.symm M]
  exact constIso_comp_hom i τ M

variable [IsClosedImmersion i] [IsClosedImmersion i₂]

end WeilConjectures.TraceFormula.Additivity
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)

namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback
local notation "C" => smallEtalePullbackComp

private theorem commute_inverse {A B : Type*} [Category* A] [Category* B] (U : A ⥤ B)
    {a b : A} {c d : B} (r : a ≅ b) (r' : c ≅ d)
    {β : U.obj a ⟶ c} {q : U.obj b ⟶ d}
    (h : β ≫ r'.hom = U.map r.hom ≫ q) :
    U.map r.inv ≫ β = q ≫ r'.inv := by
  apply (cancel_mono r'.hom).1
  simp only [Category.assoc, h, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

private theorem compose_coefficients {A B : Type*} [Category* A] [Category* B] (U : A ⥤ B)
    {x y z : A} {a b c d e : B} (u : x ⟶ y) (r : y ⟶ z)
    {β : U.obj z ⟶ a} {q : U.obj y ⟶ b} {f : a ⟶ d} {g : b ⟶ c}
    {r₀ : b ⟶ a} {r₁ : c ⟶ d} {δ : U.obj x ⟶ e} {w : e ⟶ c}
    (h₀ : U.map r ≫ β = q ≫ r₀) (h₁ : r₀ ≫ f = g ≫ r₁)
    (h₂ : U.map u ≫ q ≫ g = δ ≫ w) :
    U.map (u ≫ r) ≫ β ≫ f = δ ≫ w ≫ r₁ := by
  rw [U.map_comp, Category.assoc, reassoc_of% h₀, h₁, ← reassoc_of% h₂]

variable {U P Y U' P' Y' : Scheme.{0}}
  (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j']
  {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
  (F : SmallEtaleAbelianSheaf Y)

variable (hPaste :
  (PB u).map ((C j p).hom.app F) ≫
      (sqPullIso j i j' u hJ.w.symm).hom.app ((PB p).obj F) ≫
      (PB j').map ((sqPullIso p v p' i hP.w.symm).hom.app F) =
    (sqPullIso (j ≫ p) v (j' ≫ p') u (hJ.paste_vert hP).w.symm).hom.app F ≫
      (C j' p').hom.app ((PB v).obj F))

set_option backward.isDefEq.respectTransparency.types false in
private theorem support_restriction_inverse
    (G : SmallEtaleAbelianSheaf P) :
    (PB u).map ((restrIsoPullback j).inv.app G) ≫ (restrCartesianMate j i u j' hJ).app G =
      (sqPullIso j i j' u hJ.w.symm).hom.app G ≫
        (restrIsoPullback j').inv.app ((PB i).obj G) :=
  commute_inverse (PB u) ((restrIsoPullback j).app G)
    ((restrIsoPullback j').app ((PB i).obj G))
    (restrCartesianMate_eq_sqPullIso j i u j' hJ G)

set_option backward.isDefEq.respectTransparency.types false in
private theorem support_restriction_naturality {G H : SmallEtaleAbelianSheaf P'}
    (e : G ⟶ H) :
    (restrIsoPullback j').inv.app G ≫ (restr j').map e =
      (PB j').map e ≫ (restrIsoPullback j').inv.app H :=
  ((restrIsoPullback j').inv.naturality e).symm

include hPaste in
set_option backward.isDefEq.respectTransparency.types false in

theorem supportCoefficientPaste :
    (PB u).map ((C j p).hom.app F ≫
        (restrIsoPullback j).inv.app ((PB p).obj F)) ≫
      (restrCartesianMate j i u j' hJ).app ((PB p).obj F) ≫
      (restr j').map ((sqPullIso p v p' i hP.w.symm).hom.app F) =
    (sqPullIso (j ≫ p) v (j' ≫ p') u (hJ.paste_vert hP).w.symm).hom.app F ≫
      ((C j' p').hom.app ((PB v).obj F) ≫
        (restrIsoPullback j').inv.app ((PB p').obj ((PB v).obj F))) := by
  exact compose_coefficients (PB u) ((C j p).hom.app F)
    ((restrIsoPullback j).inv.app ((PB p).obj F))
    (support_restriction_inverse j j' hJ ((PB p).obj F))
    (support_restriction_naturality j' ((sqPullIso p v p' i hP.w.symm).hom.app F))
    hPaste

end WeilConjectures.Etale.TraceFlat
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)

namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback
local notation "C" => smallEtalePullbackComp

variable {U P Y U' P' Y' : Scheme.{0}}
  (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j']
  {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
  (F : SmallEtaleAbelianSheaf Y)

variable (hPaste :
  (PB u).map ((C j p).hom.app F) ≫
      (sqPullIso j i j' u hJ.w.symm).hom.app ((PB p).obj F) ≫
      (PB j').map ((sqPullIso p v p' i hP.w.symm).hom.app F) =
    (sqPullIso (j ≫ p) v (j' ≫ p') u (hJ.paste_vert hP).w.symm).hom.app F ≫
      (C j' p').hom.app ((PB v).obj F))

include hPaste in
set_option backward.isDefEq.respectTransparency.types false in

theorem supportCoefficientMap :
    (shriek j').map (
        (PB u).map ((C j p).hom.app F ≫ (restrIsoPullback j).inv.app ((PB p).obj F)) ≫
        (restrCartesianMate j i u j' hJ).app ((PB p).obj F) ≫
        (restr j').map ((sqPullIso p v p' i hP.w.symm).hom.app F)) =
    (shriek j').map ((sqPullIso (j ≫ p) v (j' ≫ p') u (hJ.paste_vert hP).w.symm).hom.app F) ≫
      (shriek j').map ((C j' p').hom.app ((PB v).obj F) ≫
        (restrIsoPullback j').inv.app ((PB p').obj ((PB v).obj F))) := by
  let J := shriek j'
  let x := (PB (j' ≫ p')).obj ((PB v).obj F)
  let y := (restr j').obj ((PB p').obj ((PB v).obj F))
  let d : (PB u).obj ((PB (j ≫ p)).obj F) ⟶ x :=
    (sqPullIso (j ≫ p) v (j' ≫ p') u (hJ.paste_vert hP).w.symm).hom.app F
  let e : x ⟶ y := (C j' p').hom.app ((PB v).obj F) ≫
    (restrIsoPullback j').inv.app ((PB p').obj ((PB v).obj F))
  let H (g : (PB u).obj ((PB (j ≫ p)).obj F) ⟶ y) := J.map g
  exact (congrArg H (supportCoefficientPaste j p j' p' hJ hP F hPaste)).trans (J.map_comp d e)

end WeilConjectures.Etale.TraceFlat
end

end

section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.Trace.IteratedBaseChange
local notation "𝒜" => smallEtalePullbackPushforwardAdjunction
variable {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y) (l : Y ⟶ Z)

theorem pushforward_assoc_for_mates :
    Functor.isoWhiskerLeft (smallEtalePushforward f) (smallEtalePushforwardComp g l) ≪≫
      smallEtalePushforwardComp f (g ≫ l) =
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (smallEtalePushforwardComp f g) (smallEtalePushforward l) ≪≫
      smallEtalePushforwardComp (f ≫ g) l ≪≫
      eqToIso (congrArg smallEtalePushforward (Category.assoc f g l)) := by
  have h := smallEtalePushforwardComp_assoc f g l
  calc
    _ = (Functor.associator _ _ _).symm ≪≫
        ((Functor.associator _ _ _) ≪≫
          Functor.isoWhiskerLeft (smallEtalePushforward f) (smallEtalePushforwardComp g l) ≪≫
          smallEtalePushforwardComp f (g ≫ l)) := by simp
    _ = _ := by rw [← h]

theorem smallEtalePullbackMate_assoc :
    Functor.isoWhiskerLeft (smallEtalePullback l)
      (Adjunction.leftAdjointCompIso (𝒜 g) (𝒜 f) (𝒜 (f ≫ g))
        (smallEtalePushforwardComp f g)) ≪≫
      Adjunction.leftAdjointCompIso (𝒜 l) (𝒜 (f ≫ g)) (𝒜 (f ≫ g ≫ l))
        (smallEtalePushforwardComp (f ≫ g) l ≪≫
          eqToIso (congrArg smallEtalePushforward (Category.assoc f g l))) =
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Adjunction.leftAdjointCompIso (𝒜 l) (𝒜 g) (𝒜 (g ≫ l))
          (smallEtalePushforwardComp g l)) (smallEtalePullback f) ≪≫
      Adjunction.leftAdjointCompIso (𝒜 (g ≫ l)) (𝒜 f) (𝒜 (f ≫ g ≫ l))
        (smallEtalePushforwardComp f (g ≫ l)) :=
  Adjunction.leftAdjointCompIso_assoc (𝒜 l) (𝒜 g) (𝒜 f) (𝒜 (g ≫ l)) (𝒜 (f ≫ g))
    (𝒜 (f ≫ g ≫ l)) (smallEtalePushforwardComp g l) (smallEtalePushforwardComp f g)
    (smallEtalePushforwardComp (f ≫ g) l ≪≫
      eqToIso (congrArg smallEtalePushforward (Category.assoc f g l)))
    (smallEtalePushforwardComp f (g ≫ l)) (pushforward_assoc_for_mates f g l)
end WeilConjectures.CurveTrace.Trace.IteratedBaseChange
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.Trace.IteratedBaseChange
local notation "𝒜" => smallEtalePullbackPushforwardAdjunction

theorem mateComp_transport {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : X ⟶ Z) (e : f ≫ g = h) :
    Adjunction.leftAdjointCompIso (𝒜 g) (𝒜 f) (𝒜 h)
      (smallEtalePushforwardComp f g ≪≫ eqToIso (congrArg smallEtalePushforward e)) =
    (smallEtalePullbackComp f g).symm ≪≫ eqToIso (congrArg smallEtalePullback e) := by
  subst h
  simp only [eqToIso_refl, Iso.trans_refl, smallEtalePullbackComp]
  rfl
end WeilConjectures.CurveTrace.Trace.IteratedBaseChange
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.Trace.IteratedBaseChange
variable {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y) (l : Y ⟶ Z)

theorem smallEtalePullbackComp_assoc :
    Functor.isoWhiskerLeft (smallEtalePullback l) (smallEtalePullbackComp f g).symm ≪≫
      ((smallEtalePullbackComp (f ≫ g) l).symm ≪≫
        eqToIso (congrArg smallEtalePullback (Category.assoc f g l))) =
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (smallEtalePullbackComp g l).symm (smallEtalePullback f) ≪≫
      (smallEtalePullbackComp f (g ≫ l)).symm := by
  have h := smallEtalePullbackMate_assoc f g l
  rw [mateComp_transport (f ≫ g) l (f ≫ g ≫ l) (Category.assoc f g l)] at h
  change Functor.isoWhiskerLeft (smallEtalePullback l) (smallEtalePullbackComp f g).symm ≪≫
      ((smallEtalePullbackComp (f ≫ g) l).symm ≪≫
        eqToIso (congrArg smallEtalePullback (Category.assoc f g l))) =
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (smallEtalePullbackComp g l).symm (smallEtalePullback f) ≪≫
      (smallEtalePullbackComp f (g ≫ l)).symm at h
  exact h
end WeilConjectures.CurveTrace.Trace.IteratedBaseChange
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

universe u

namespace WeilConjectures.Etale

variable {U P Y U' P' Y' : Scheme.{u}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

theorem higherShriekBaseChange_app (q : ℕ) (F : SmallEtaleAbelianSheaf U) :
    (higherShriekBaseChange j p j' p' hJ hP q).app F =
      higherDirectImageBaseChange hP q ((shriek j).obj F) ≫
        (higherDirectImage p' q).map ((shriekCartesianIso j i u j' hJ).hom.app F) := by
  simp [higherShriekBaseChange, higherDirectImageBaseChangeNat]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (pullbackCongr sqPullIso sqPullIso_const)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
open WeilConjectures.PoincareDuality.TraceFK (affineLineHigherExcision etaleAug)

namespace WeilConjectures.Etale.BC5x

local notation "PB" => smallEtalePullback

section PasteAbstract

variable (P : ∀ {X Y : Scheme.{0}}, (X ⟶ Y) →
    (SmallEtaleAbelianSheaf Y ⥤ SmallEtaleAbelianSheaf X))
  (c : ∀ {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z), P (f ≫ g) ≅ P g ⋙ P f)
  (e : ∀ {X Y : Scheme.{0}} {a b : X ⟶ Y}, a = b → (P a ≅ P b))
  (he : ∀ {X Y : Scheme.{0}} (a : X ⟶ Y), (e (rfl : a = a)).hom = 𝟙 _)

include he in
private theorem pasteAbstract_trans {X Y : Scheme.{0}} {a b d : X ⟶ Y} (h₁ : a = b)
    (h₂ : b = d) (G : SmallEtaleAbelianSheaf Y) {Z : SmallEtaleAbelianSheaf X}
    (k : (P d).obj G ⟶ Z) :
    (e h₁).hom.app G ≫ (e h₂).hom.app G ≫ k = (e (h₁.trans h₂)).hom.app G ≫ k := by
  subst h₁ h₂
  simp [he]

include he in
private theorem pasteAbstract_transportLeft {A B C : Scheme.{0}} (x y : A ⟶ B) (hxy : x = y)
    (g : B ⟶ C) (G : SmallEtaleAbelianSheaf C) :
    (c x g).hom.app G ≫ (e hxy).hom.app ((P g).obj G) =
      (e (congrArg (· ≫ g) hxy)).hom.app G ≫ (c y g).hom.app G := by
  subst hxy
  simp [he]

include he in
private theorem pasteAbstract_transportRight {A B C : Scheme.{0}} (f : A ⟶ B) (x y : B ⟶ C)
    (hxy : x = y) (G : SmallEtaleAbelianSheaf C) :
    (c f x).hom.app G ≫ (P f).map ((e hxy).hom.app G) =
      (e (congrArg (f ≫ ·) hxy)).hom.app G ≫ (c f y).hom.app G := by
  subst hxy
  simp [he]

variable (hc : ∀ {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y) (l : Y ⟶ Z),
    Functor.isoWhiskerLeft (P l) (c f g).symm ≪≫
      ((c (f ≫ g) l).symm ≪≫ e (Category.assoc f g l)) =
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (c g l).symm (P f) ≪≫ (c f (g ≫ l)).symm)

include hc in
private theorem pasteAbstract_cocycle {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y)
    (l : Y ⟶ Z) (G : SmallEtaleAbelianSheaf Z) :
    (c (f ≫ g) l).hom.app G ≫ (c f g).hom.app ((P l).obj G) =
      (e (Category.assoc f g l)).hom.app G ≫ (c f (g ≫ l)).hom.app G ≫
        (P f).map ((c g l).hom.app G) := by
  have h := congrArg (fun i => i.inv.app G) (hc f g l)
  simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.comp_id, Category.assoc] at h
  rw [← h, Iso.hom_inv_id_app_assoc]

include hc he in
private theorem pasteAbstract_cocycle' {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y)
    (l : Y ⟶ Z) (G : SmallEtaleAbelianSheaf Z) :
    (c f (g ≫ l)).hom.app G ≫ (P f).map ((c g l).hom.app G) =
      (e (Category.assoc f g l).symm).hom.app G ≫ (c (f ≫ g) l).hom.app G ≫
        (c f g).hom.app ((P l).obj G) := by
  rw [pasteAbstract_cocycle P c e hc f g l G, pasteAbstract_trans P e he]
  simp [he]

include hc he in
private theorem pasteAbstract {U P₀ Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P₀) (p : P₀ ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
    (u : U' ⟶ U) (i : P' ⟶ P₀) (v : Y' ⟶ Y)
    (hj : u ≫ j = j' ≫ i) (hp : i ≫ p = p' ≫ v) (h : u ≫ (j ≫ p) = (j' ≫ p') ≫ v)
    (F : SmallEtaleAbelianSheaf Y) :
    (P u).map ((c j p).hom.app F) ≫ ((c u j).symm ≪≫ e hj ≪≫ c j' i).hom.app ((P p).obj F) ≫
        (P j').map (((c i p).symm ≪≫ e hp ≪≫ c p' v).hom.app F) =
      ((c u (j ≫ p)).symm ≪≫ e h ≪≫ c (j' ≫ p') v).hom.app F ≫
        (c j' p').hom.app ((P v).obj F) := by
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc]
  rw [← cancel_epi ((c u (j ≫ p)).hom.app F), Iso.hom_inv_id_app_assoc,
    reassoc_of% (pasteAbstract_cocycle' P c e he hc u j p F), Iso.hom_inv_id_app_assoc,
    reassoc_of% (pasteAbstract_transportLeft P c e he (u ≫ j) (j' ≫ i) hj p F),
    reassoc_of% (pasteAbstract_cocycle P c e hc j' i p F),
    ← Functor.map_comp_assoc (P j') ((c i p).hom.app F), Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp,
    reassoc_of% (pasteAbstract_transportRight P c e he j' (i ≫ p) (p' ≫ v) hp F),
    pasteAbstract_cocycle' P c e he hc j' p' v F]
  simp only [pasteAbstract_trans P e he]

end PasteAbstract

private theorem pullbackCongr_refl_hom {X Y : Scheme.{0}} (a : X ⟶ Y) :
    (pullbackCongr (rfl : a = a)).hom = 𝟙 _ := by
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom]

private theorem smallEtalePullbackComp_assoc' {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y)
    (l : Y ⟶ Z) :
    Functor.isoWhiskerLeft (smallEtalePullback l) (smallEtalePullbackComp f g).symm ≪≫
      ((smallEtalePullbackComp (f ≫ g) l).symm ≪≫ pullbackCongr (Category.assoc f g l)) =
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (smallEtalePullbackComp g l).symm (smallEtalePullback f) ≪≫
        (smallEtalePullbackComp f (g ≫ l)).symm :=
  WeilConjectures.CurveTrace.Trace.IteratedBaseChange.smallEtalePullbackComp_assoc f g l

private theorem sqPullIso_eq {U P₀ U' P' : Scheme.{0}} (j : U ⟶ P₀) (j' : U' ⟶ P')
    (i : P' ⟶ P₀) (u : U' ⟶ U) (hj : u ≫ j = j' ≫ i) :
    sqPullIso j i j' u hj.symm =
      (smallEtalePullbackComp u j).symm ≪≫ pullbackCongr hj ≪≫ smallEtalePullbackComp j' i :=
  rfl

private theorem sqPullIso_vertical {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
    {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v) (F : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullback u).map ((smallEtalePullbackComp j p).hom.app F) ≫
        (sqPullIso j i j' u hJ.w.symm).hom.app ((smallEtalePullback p).obj F) ≫
        (smallEtalePullback j').map ((sqPullIso p v p' i hP.w.symm).hom.app F) =
      (sqPullIso (j ≫ p) v (j' ≫ p') u (hJ.paste_vert hP).w.symm).hom.app F ≫
        (smallEtalePullbackComp j' p').hom.app ((smallEtalePullback v).obj F) := by
  rw [sqPullIso_eq j j' i u hJ.w, sqPullIso_eq p p' v i hP.w,
    sqPullIso_eq (j ≫ p) (j' ≫ p') v u (hJ.paste_vert hP).w]
  exact pasteAbstract @smallEtalePullback @smallEtalePullbackComp @pullbackCongr
    @pullbackCongr_refl_hom @smallEtalePullbackComp_assoc'
    j p j' p' u i v hJ.w hP.w (hJ.paste_vert hP).w F

local notation "C" => smallEtalePullbackComp

set_option backward.isDefEq.respectTransparency.types false in
private theorem forgetSupport_app {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Y) (F : SmallEtaleAbelianSheaf Y) :
    (forgetSupport j p).app F =
      (shriek j).map ((C j p).hom.app F ≫ (restrIsoPullback j).inv.app ((PB p).obj F)) ≫
      (shriekAdj j).counit.app ((PB p).obj F) := by
  simp only [forgetSupport, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Iso.trans_hom, Iso.symm_hom, Functor.associator_hom_app, Functor.rightUnitor_hom_app,
    Category.id_comp]
  rfl

private theorem assembleCounit {A B : Type*} [Category* A] [Category* B]
    (I : A ⥤ B) {x y : A} {u₀ u₁ u₂ u₃ : B}
    (e : I.obj y ⟶ u₃) (k : I.obj x ⟶ u₀)
    {f f' : x ⟶ y} {g : u₁ ⟶ u₃} {ε : u₂ ⟶ u₃}
    {m : u₀ ⟶ u₂} {d : u₀ ⟶ u₁} {a : u₁ ⟶ u₂}
    (hf : f = f') (hg : g = a ≫ ε) (hm : m = d ≫ a)
    (ht : I.map f' ≫ e = k ≫ m ≫ ε) :
    I.map f ≫ e = (k ≫ d) ≫ g := by
  rw [hf, hg, ht, hm]
  simp only [Category.assoc]

variable {U P Y U' P' Y' : Scheme.{0}}
  (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j']
  {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

set_option backward.isDefEq.respectTransparency.types false in

private theorem forgetSquare (F : SmallEtaleAbelianSheaf Y) :
    (PB i).map ((forgetSupport j p).app F) ≫ (sqPullIso p v p' i hP.w.symm).hom.app F =
      ((shriekCartesianIso j i u j' hJ).hom.app ((PB (j ≫ p)).obj F) ≫
        (shriek j').map ((sqPullIso (j ≫ p) v (j' ≫ p') u
          (hJ.paste_vert hP).w.symm).hom.app F)) ≫ (forgetSupport j' p').app ((PB v).obj F) :=
  assembleCounit (PB i) ((sqPullIso p v p' i hP.w.symm).hom.app F)
    ((shriekCartesianIso j i u j' hJ).hom.app ((PB (j ≫ p)).obj F))
    (forgetSupport_app j p F) (forgetSupport_app j' p' ((PB v).obj F))
    (supportCoefficientMap j p j' p' hJ hP F (sqPullIso_vertical j p j' p' hJ hP F))
    (supportCounitTransport j p j' p' hJ hP F)

set_option backward.isDefEq.respectTransparency.types false in

private theorem forgetSupport_const (M : Ab.{1}) :
    (forgetSupport j p).app (const Y M) ≫ (constIso p M).hom =
      (shriek j).map (constIso (j ≫ p) M).hom ≫ etaleAug j M := by
  have h1 : (C j p).hom.app (const Y M) ≫ (PB j).map (constIso p M).hom =
      (constIso (j ≫ p) M).hom ≫ (constIso j M).inv := by
    rw [← cancel_mono (constIso j M).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← constIso_comp_hom p j M, Iso.hom_inv_id_app_assoc]
  have hε : (shriekAdj j).counit.app ((PB p).obj (const Y M)) ≫ (constIso p M).hom =
      (shriek j).map ((restr j).map (constIso p M).hom) ≫
        (shriekAdj j).counit.app (const P M) :=
    ((shriekAdj j).counit.naturality (constIso p M).hom).symm
  have hr : (restrIsoPullback j).inv.app ((PB p).obj (const Y M)) ≫
      (restr j).map (constIso p M).hom =
        (PB j).map (constIso p M).hom ≫ (restrIsoPullback j).inv.app (const P M) :=
    ((restrIsoPullback j).inv.naturality (constIso p M).hom).symm
  rw [forgetSupport_app, Category.assoc, hε, ← Functor.map_comp_assoc, Category.assoc, hr,
    reassoc_of% h1]
  simp only [etaleAug, Iso.trans_inv, Iso.app_inv, Functor.map_comp, Category.assoc]

private theorem constSq {P₁ Y₁ P₂ Y₂ : Scheme.{0}} (p₁ : P₁ ⟶ Y₁) (p₂ : P₂ ⟶ Y₂) {i₁ : P₂ ⟶ P₁}
    {v₁ : Y₂ ⟶ Y₁} (hP₁ : IsPullback i₁ p₂ p₁ v₁) (M : Ab.{1}) :
    (PB i₁).map (constIso p₁ M).hom ≫ (constIso i₁ M).hom =
      (sqPullIso p₁ v₁ p₂ i₁ hP₁.w.symm).hom.app (const Y₁ M) ≫
        (PB p₂).map (constIso v₁ M).hom ≫ (constIso p₂ M).hom :=
  (sqPullIso_const p₁ v₁ p₂ i₁ hP₁.w.symm M).symm

private theorem star_abstract {𝒜 ℬ 𝒟 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒟]
    (I : 𝒜 ⥤ 𝒟) (J' : ℬ ⥤ 𝒟)
    {a0 a1 a2 a3 : 𝒜} {b0 b1 b2 b3 b4 : ℬ} {d e1 e2 : 𝒟}
    {sκ : a0 ⟶ a1} {aug : a1 ⟶ a3} {fS : a0 ⟶ a2} {cp : a2 ⟶ a3}
    {ci : I.obj a3 ⟶ d} {sq1 : I.obj a2 ⟶ e1} {x : e1 ⟶ e2} {cp' : e2 ⟶ d}
    {k0 : I.obj a0 ⟶ J'.obj b0} {s2 : b0 ⟶ b1} {fS1 : J'.obj b1 ⟶ e1}
    {y : b1 ⟶ b2} {fS2 : J'.obj b2 ⟶ e2} {c' : b2 ⟶ b3} {aug' : J'.obj b3 ⟶ d}
    {uκ : b0 ⟶ b4} {cu : b4 ⟶ b3} {k1 : I.obj a1 ⟶ J'.obj b4} [Epi (I.map sκ)]
    (hA : sκ ≫ aug = fS ≫ cp) (hA' : fS2 ≫ cp' = J'.map c' ≫ aug')
    (hB1 : I.map cp ≫ ci = sq1 ≫ x ≫ cp') (hB2 : s2 ≫ y ≫ c' = uκ ≫ cu)
    (hN : fS1 ≫ x = J'.map y ≫ fS2) (hS : I.map sκ ≫ k1 = k0 ≫ J'.map uκ)
    (hQ : I.map fS ≫ sq1 = (k0 ≫ J'.map s2) ≫ fS1) :
    I.map aug ≫ ci = k1 ≫ J'.map cu ≫ aug' := by
  rw [← cancel_epi (I.map sκ), ← I.map_comp_assoc, hA, I.map_comp_assoc, hB1, reassoc_of% hQ,
    reassoc_of% hS, reassoc_of% hN, hA', ← J'.map_comp_assoc, ← J'.map_comp_assoc,
    ← J'.map_comp_assoc, Category.assoc, hB2, J'.map_comp_assoc]

include p p' hP in
set_option backward.isDefEq.respectTransparency.types false in

private theorem etaleAug_baseChange (M : Ab.{1}) :
    (PB i).map (etaleAug j M) ≫ (constIso i M).hom =
      (shriekCartesianIso j i u j' hJ).hom.app (const U M) ≫
        (shriek j').map (constIso u M).hom ≫ etaleAug j' M := by
  have hA : (shriek j).map (constIso (j ≫ p) M).hom ≫ etaleAug j M =
      (forgetSupport j p).app (const Y M) ≫ (constIso p M).hom :=
    (forgetSupport_const j p M).symm
  have hA' : (forgetSupport j' p').app (const Y' M) ≫ (constIso p' M).hom =
      (shriek j').map (constIso (j' ≫ p') M).hom ≫ etaleAug j' M :=
    forgetSupport_const j' p' M
  have hB1 := constSq p p' hP M
  have hB2 := (constSq (j ≫ p) (j' ≫ p') (hJ.paste_vert hP) M).symm
  have hN : (forgetSupport j' p').app ((PB v).obj (const Y M)) ≫ (PB p').map (constIso v M).hom =
      (shriek j').map ((PB (j' ≫ p')).map (constIso v M).hom) ≫
        (forgetSupport j' p').app (const Y' M) :=
    ((forgetSupport j' p').naturality (constIso v M).hom).symm
  have hS : (PB i).map ((shriek j).map (constIso (j ≫ p) M).hom) ≫
      (shriekCartesianIso j i u j' hJ).hom.app (const U M) =
        (shriekCartesianIso j i u j' hJ).hom.app ((PB (j ≫ p)).obj (const Y M)) ≫
          (shriek j').map ((PB u).map (constIso (j ≫ p) M).hom) :=
    (shriekCartesianIso j i u j' hJ).hom.naturality (constIso (j ≫ p) M).hom
  have hQ := forgetSquare j p j' p' hJ hP (const Y M)
  exact star_abstract (PB i) (shriek j') hA hA' hB1 hB2 hN hS hQ

end WeilConjectures.Etale.BC5x

namespace WeilConjectures.Etale

open BC5x

set_option backward.isDefEq.respectTransparency.types false in

/-- The excision isomorphism for the affine line commutes with base change -/
theorem _root_.solution {A A' : Type} [CommRing A] [CommRing A']
    {v : Spec (.of A') ⟶ Spec (.of A)} {g' : P1 A' ⟶ P1 A}
    {u : Spec (.of (Polynomial A')) ⟶ Spec (.of (Polynomial A))}
    (hJ : IsPullback u (P1.ιU A') (P1.ιU A) g') (hP : IsPullback g' (P1.π A') (P1.π A) v)
    (M : Ab.{1}) :
    (smallEtalePullback v).map ((affineLineHigherExcision A).hom.app M) ≫
        higherDirectImageBaseChange hP 2 (const (P1 A) M) ≫
        (higherDirectImage (P1.π A') 2).map (constIso g' M).hom =
      (higherShriekBaseChange (P1.ιU A) (P1.π A) (P1.ιU A') (P1.π A') hJ hP 2).app
          (const (Spec (.of (Polynomial A))) M) ≫
        (RfShriek.higher (P1.ιU A') (P1.π A') 2).map (constIso u M).hom ≫
        (affineLineHigherExcision A').hom.app M := by
  rw [WeilConjectures.Etale.affineLineHigherExcision_hom_app,
    WeilConjectures.Etale.affineLineHigherExcision_hom_app, higherShriekBaseChange_app]
  let H' := higherDirectImage (P1.π A') 2
  have hn : (smallEtalePullback v).map
      ((higherDirectImage (P1.π A) 2).map (etaleAug (P1.ιU A) M)) ≫
        higherDirectImageBaseChange hP 2 (const (P1 A) M) =
      higherDirectImageBaseChange hP 2 ((shriek (P1.ιU A)).obj (const _ M)) ≫
        H'.map ((smallEtalePullback g').map (etaleAug (P1.ιU A) M)) :=
    (higherDirectImageBaseChangeNat hP 2).naturality (etaleAug (P1.ιU A) M)
  have hs := etaleAug_baseChange (P1.ιU A) (P1.π A) (P1.ιU A') (P1.π A') hJ hP M
  have hR : (RfShriek.higher (P1.ιU A') (P1.π A') 2).map (constIso u M).hom =
      H'.map ((shriek (P1.ιU A')).map (constIso u M).hom) := rfl
  rw [WeilConjectures.Etale.affineLineNaturalMap, WeilConjectures.Etale.affineLineNaturalMap, reassoc_of% hn,
    hR, ← H'.map_comp, hs]
  simp only [H', Functor.map_comp, Category.assoc]

end WeilConjectures.Etale
end

end
