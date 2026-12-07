-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.qfTrace_openFiniteModel_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:49:26.199076+00:00
-- url     : https://prove2.me/submissions/654c07e7-8c7f-42f4-8f23-8b184f56505a

import Mathlib
import Definitions.hex_15.hex_f6.Def_WeilConjectures_Etale_TraceFlatPullbackPasteConst
import Definitions.hex_e5.hex_ba.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionPullback
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp
import Definitions.hex_83.hex_32.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceHeavy
import Theorems.hex_41.hex_05.Thm_WeilConjectures_Etale_TraceFlat_supportCounitTransport
import Theorems.hex_29.hex_b5.Thm_WeilConjectures_Etale_TraceFlat_supportedTrace_higherZero_baseChange_of_coefficient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.qfTrace_openFiniteModel_baseChange`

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

open private WeilConjectures.Etale.TraceFlat.squareNormalizer from Definitions.hex_15.hex_f6.Def_WeilConjectures_Etale_TraceFlatPullbackPasteConst

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso sqPullIso_const)

namespace WeilConjectures.Etale.TraceFlat
open private squareNormalizer from Definitions.hex_15.hex_f6.Def_WeilConjectures_Etale_TraceFlatPullbackPasteConst

private theorem normalizeLeft {C D E F : Type*}
    [Category* C] [Category* D] [Category* E] [Category* F]
    (J : C ⥤ D) (I : C ⥤ E) (Q : D ⥤ F) (L : E ⥤ F)
    {x y : C} {v w : E} {a₀ a₁ : D} {b₁ : F}
    (a : a₀ ⟶ J.obj x) (q : x ⟶ y) (s : J.obj y ⟶ a₁)
    (c : a₀ ⟶ a₁) (e : I.obj x ⟶ v) (e' : v ⟶ w) (i : I.obj y ⟶ w)
    (b : Q.obj (J.obj x) ⟶ L.obj (I.obj x)) (b' : Q.obj (J.obj y) ⟶ L.obj (I.obj y))
    (t : L.obj w ⟶ b₁)
    (u : Q.obj a₁ ⟶ b₁) (z : L.obj v ⟶ b₁)
    (hz : z = L.map e' ≫ t) (hp : e ≫ e' = I.map q ≫ i)
    (hj : b' ≫ L.map i ≫ t = Q.map s ≫ u)
    (hn : b ≫ L.map (I.map q) = Q.map (J.map q) ≫ b')
    (hl : a ≫ J.map q ≫ s = c) :
    (Q.map a ≫ b ≫ L.map e) ≫ z = Q.map c ≫ u := by
  calc
    _ = Q.map a ≫ b ≫ L.map (e ≫ e') ≫ t := by
      simp only [hz, Category.assoc, L.map_comp]
    _ = Q.map a ≫ Q.map (J.map q) ≫ b' ≫ L.map i ≫ t := by
      simp only [hp, L.map_comp, Category.assoc, reassoc_of% hn]
    _ = Q.map c ≫ u := by
      rw [hj, ← Q.map_comp_assoc, ← Q.map_comp_assoc, Category.assoc a, hl]

private theorem normalizeRight {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D)
    {x y z : C} {u v w : D}
    (a : u ⟶ L.obj x) (f : x ⟶ y) (g : y ⟶ z) (t : L.obj z ⟶ w)
    (b : u ⟶ v) (c : v ⟶ L.obj y) (d : v ⟶ w)
    (hn : a ≫ L.map f = b ≫ c) (hc : c ≫ L.map g ≫ t = d) :
    a ≫ L.map (f ≫ g) ≫ t = b ≫ d := by
  simp only [L.map_comp, Category.assoc]
  rw [reassoc_of% hn, hc]

set_option backward.isDefEq.respectTransparency.types false in
private theorem normalizeComp {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) (A : Ab.{1}) :
    (smallEtalePullbackComp j p).hom.app (const Y A) ≫
      (smallEtalePullback j).map (constIso p A).hom ≫ (constIso j A).hom =
    (constIso (j ≫ p) A).hom := by
  rw [← constIso_comp_hom p j A, Iso.hom_inv_id_app_assoc]

set_option backward.isDefEq.respectTransparency.types false in
private theorem normalizeCompPullback {U P Y S : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    (v : Y ⟶ S) (A : Ab.{1}) :
    (smallEtalePullbackComp j p).hom.app ((smallEtalePullback v).obj (const S A)) ≫
      (smallEtalePullback j).map
        ((smallEtalePullback p).map (constIso v A).hom ≫ (constIso p A).hom) ≫
      (constIso j A).hom =
    (smallEtalePullback (j ≫ p)).map (constIso v A).hom ≫ (constIso (j ≫ p) A).hom :=
  normalizeRight (smallEtalePullback j)
    ((smallEtalePullbackComp j p).hom.app ((smallEtalePullback v).obj (const S A)))
    ((smallEtalePullback p).map (constIso v A).hom) (constIso p A).hom (constIso j A).hom
    ((smallEtalePullback (j ≫ p)).map (constIso v A).hom)
    ((smallEtalePullbackComp j p).hom.app (const Y A)) (constIso (j ≫ p) A).hom
    ((smallEtalePullbackComp j p).hom.naturality (constIso v A).hom).symm
    (normalizeComp j p A)

private theorem composeNormalizedRight {C : Type*} [Category* C] {a b c d : C}
    (u : a ⟶ b) (v : b ⟶ c) (w : c ⟶ d) (q : b ⟶ d) (p : a ⟶ d)
    (hv : v ≫ w = q) (hu : u ≫ q = p) : u ≫ v ≫ w = p :=
  (congrArg (u ≫ ·) hv).trans hu

local notation "PB" => smallEtalePullback

set_option backward.isDefEq.respectTransparency.types false in
private theorem squareLeft {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
    (u : U' ⟶ U) (i : P' ⟶ P) (v : Y' ⟶ Y)
    (hj : u ≫ j = j' ≫ i) (hp : i ≫ p = p' ≫ v) (A : Ab.{1}) :
    ((PB u).map ((smallEtalePullbackComp j p).hom.app (const Y A)) ≫
      (sqPullIso j i j' u hj.symm).hom.app ((PB p).obj (const Y A)) ≫
      (PB j').map ((sqPullIso p v p' i hp.symm).hom.app (const Y A))) ≫
      squareNormalizer j' p' v A =
    (PB u).map (constIso (j ≫ p) A).hom ≫ (constIso u A).hom := by
  let q := (constIso p A).hom
  let b := (sqPullIso j i j' u hj.symm).hom
  let w := (PB p').map (constIso v A).hom ≫ (constIso p' A).hom
  exact normalizeLeft (PB j) (PB i) (PB u) (PB j')
    ((smallEtalePullbackComp j p).hom.app (const Y A)) q
    (constIso j A).hom (constIso (j ≫ p) A).hom
    ((sqPullIso p v p' i hp.symm).hom.app (const Y A)) w (constIso i A).hom
    (b.app ((PB p).obj (const Y A))) (b.app (const P A))
    (constIso j' A).hom (constIso u A).hom (squareNormalizer j' p' v A)
    rfl (sqPullIso_const p v p' i hp.symm A) (sqPullIso_const j i j' u hj.symm A)
    (b.naturality q).symm (normalizeComp j p A)

set_option backward.isDefEq.respectTransparency.types false in
private theorem squareRight {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
    (u : U' ⟶ U) (v : Y' ⟶ Y) (h : u ≫ (j ≫ p) = (j' ≫ p') ≫ v) (A : Ab.{1}) :
    ((sqPullIso (j ≫ p) v (j' ≫ p') u h.symm).hom.app (const Y A) ≫
      (smallEtalePullbackComp j' p').hom.app ((PB v).obj (const Y A))) ≫
      squareNormalizer j' p' v A =
    (PB u).map (constIso (j ≫ p) A).hom ≫ (constIso u A).hom := by
  rw [Category.assoc]
  exact composeNormalizedRight _ _ _ _ _ (normalizeCompPullback j' p' v A)
    (sqPullIso_const (j ≫ p) v (j' ≫ p') u h.symm A)

set_option backward.isDefEq.respectTransparency.types false in

theorem sqPullIso_vertical_const {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
    (u : U' ⟶ U) (i : P' ⟶ P) (v : Y' ⟶ Y)
    (hj : u ≫ j = j' ≫ i) (hp : i ≫ p = p' ≫ v)
    (h : u ≫ (j ≫ p) = (j' ≫ p') ≫ v) (A : Ab.{1}) :
    (smallEtalePullback u).map ((smallEtalePullbackComp j p).hom.app (const Y A)) ≫
      (sqPullIso j i j' u hj.symm).hom.app ((smallEtalePullback p).obj (const Y A)) ≫
      (smallEtalePullback j').map ((sqPullIso p v p' i hp.symm).hom.app (const Y A)) =
    (sqPullIso (j ≫ p) v (j' ≫ p') u h.symm).hom.app (const Y A) ≫
      (smallEtalePullbackComp j' p').hom.app ((smallEtalePullback v).obj (const Y A)) := by
  haveI : IsIso (squareNormalizer j' p' v A) := by
    dsimp only [squareNormalizer]
    infer_instance
  exact (cancel_mono (squareNormalizer j' p' v A)).mp
    ((squareLeft j p j' p' u i v hj hp A).trans (squareRight j p j' p' u v h A).symm)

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback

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
  [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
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

theorem supportForgetSquare :
    (PB i).map ((forgetSupport j p).app F) ≫ (sqPullIso p v p' i hP.w.symm).hom.app F =
      ((shriekCartesianIso j i u j' hJ).hom.app ((PB (j ≫ p)).obj F) ≫
        (shriek j').map ((sqPullIso (j ≫ p) v (j' ≫ p') u
          (hJ.paste_vert hP).w.symm).hom.app F)) ≫ (forgetSupport j' p').app ((PB v).obj F) :=
  assembleCounit (PB i) ((sqPullIso p v p' i hP.w.symm).hom.app F)
    ((shriekCartesianIso j i u j' hJ).hom.app ((PB (j ≫ p)).obj F))
    (forgetSupport_app j p F) (forgetSupport_app j' p' ((PB v).obj F))
    (supportCoefficientMap j p j' p' hJ hP F hPaste)
    (supportCounitTransport j p j' p' hJ hP F)

end WeilConjectures.Etale.TraceFlat
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback

variable {U P Y U' P' Y' : Scheme.{0}}
  (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
  {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
  [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
  [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]
  (A : Ab.{1})

local notation "F" => (const Y A)
local notation "D" => (Functor.obj (PB (j ≫ p) ⋙ shriek j) F)
local notation "D'" => (Functor.obj (PB (j' ≫ p') ⋙ shriek j') (Functor.obj (PB v) F))

set_option backward.isDefEq.respectTransparency.types false in

theorem supportedTrace_higherZero_baseChange_const :
    (PB v).map ((higherDirectImageZeroIso p).hom.app D ≫ (supportedTrace j p).app F) =
      higherDirectImageBaseChange hP 0 D ≫
        (higherDirectImage p' 0).map
          ((shriekCartesianIso j i u j' hJ).hom.app ((PB (j ≫ p)).obj F) ≫
            (shriek j').map ((sqPullIso (j ≫ p) v (j' ≫ p') u
              (hJ.paste_vert hP).w.symm).hom.app F)) ≫
        (higherDirectImageZeroIso p').hom.app D' ≫
        (supportedTrace j' p').app ((PB v).obj F) :=
  supportedTrace_higherZero_baseChange_of_coefficient j p j' p' hP F _
    (supportForgetSquare j p j' p' hJ hP F
      (sqPullIso_vertical_const j p j' p' u i v hJ.w hP.w (hJ.paste_vert hP).w A))

end WeilConjectures.Etale.TraceFlat
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback

set_option backward.isDefEq.respectTransparency.types false in

theorem qfTrace_openFiniteModel_app {U P Y : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j] [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (F : SmallEtaleAbelianSheaf Y) :
    (qfTrace (openFiniteModel j p)).app F =
      (higherDirectImageZeroIso p).hom.app ((PB (j ≫ p) ⋙ shriek j).obj F) ≫
        (supportedTrace j p).app F := by
  let D := (PB (j ≫ p) ⋙ shriek j).obj F
  let H := higher (openFiniteModel j p) 0
  let Z := (higherDirectImageZeroIso p).hom.app D
  let τ := (supportedTrace j p).app F
  change H.map (𝟙 ((PB (j ≫ p)).obj F)) ≫ Z ≫ 𝟙 _ ≫ τ = Z ≫ τ
  rw [H.map_id, Category.id_comp, Category.id_comp]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

private theorem replaceTracePair {C D : Type*} [Category* C] [Category* D] (I : C ⥤ D)
    {x y : C} {z w : D} (e : I.obj x ⟶ z) (c : z ⟶ w)
    {f f' : x ⟶ y} {g g' : w ⟶ I.obj y}
    (hf : f = f') (hg : g = g') (h : I.map f' = e ≫ c ≫ g') :
    I.map f = e ≫ c ≫ g := by
  rw [hf, hg]
  exact h

local notation "PB" => smallEtalePullback

set_option backward.isDefEq.respectTransparency.types false in

theorem qfTrace_openFiniteModel_readback {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
    [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]
    (v : Y' ⟶ Y) (F : SmallEtaleAbelianSheaf Y) {M : SmallEtaleAbelianSheaf Y'}
    (b : (PB v).obj ((higher (openFiniteModel j p) 0).obj ((PB (j ≫ p)).obj F)) ⟶ M)
    (c : M ⟶ (higher (openFiniteModel j' p') 0).obj ((PB (j' ≫ p')).obj ((PB v).obj F)))
    (h : (PB v).map ((higherDirectImageZeroIso p).hom.app ((PB (j ≫ p) ⋙ shriek j).obj F) ≫
        (supportedTrace j p).app F) =
      b ≫ c ≫
        (higherDirectImageZeroIso p').hom.app ((PB (j' ≫ p') ⋙ shriek j').obj ((PB v).obj F)) ≫
        (supportedTrace j' p').app ((PB v).obj F)) :
    (PB v).map ((qfTrace (openFiniteModel j p)).app F) =
      b ≫ c ≫ (qfTrace (openFiniteModel j' p')).app ((PB v).obj F) :=
  replaceTracePair (PB v) b c (qfTrace_openFiniteModel_app j p F)
    (qfTrace_openFiniteModel_app j' p' ((PB v).obj F)) h

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.TraceFormula.Additivity (sqPullIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback

set_option backward.isDefEq.respectTransparency.types false in

/-- The quasi-finite trace commutes with base change -/
theorem _root_.solution {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
    [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
    {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')] (A : Ab.{1}) :
    (PB v).map ((qfTrace (openFiniteModel j p)).app (const Y A)) =
      higherDirectImageBaseChange hP 0 ((PB (j ≫ p) ⋙ shriek j).obj (const Y A)) ≫
        (higherDirectImage p' 0).map
          ((shriekCartesianIso j i u j' hJ).hom.app ((PB (j ≫ p)).obj (const Y A)) ≫
            (shriek j').map ((sqPullIso (j ≫ p) v (j' ≫ p') u
              (hJ.paste_vert hP).w.symm).hom.app (const Y A))) ≫
        (qfTrace (openFiniteModel j' p')).app ((PB v).obj (const Y A)) :=
  qfTrace_openFiniteModel_readback j p j' p' v (const Y A) _ _
    (supportedTrace_higherZero_baseChange_const j p j' p' hJ hP A)

end WeilConjectures.PoincareDuality.TraceFK
end

end
