-- Prove2me | solution 1 for WeilConjectures.Etale.relativeAffineTopPoint_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T13:05:11.572423+00:00
-- url     : https://prove2.me/submissions/45cfb4bf-893a-4080-ad3e-4dd05e9ff785

import Mathlib
import Definitions.hex_16.hex_4d.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffinePointHeavy
import Theorems.hex_69.hex_2e.Thm_WeilConjectures_TraceFormula_Proj_higherDirectImageBaseChange_zero
import Theorems.hex_7e.hex_b2.Thm_WeilConjectures_PoincareDuality_TraceFK_bcMap_paste_vert_six
import Theorems.hex_ef.hex_25.Thm_WeilConjectures_Etale_clopenIso_baseChange
import Theorems.hex_a2.hex_e4.Thm_WeilConjectures_Etale_higherShriekBaseChangeLevels_app
import Theorems.hex_39.hex_32.Thm_WeilConjectures_Etale_pushforwardId_baseChange_const

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeAffineTopPoint_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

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
open WeilConjectures.Etale
open WeilConjectures.Etale.ShriekFin (clopenIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
open WeilConjectures.PoincareDuality.TraceFK (relativeAffineTopPoint)
open WeilConjectures.PoincareDuality (CurveTr.Dsh CurveTr.Lseq)

namespace WeilConjectures.Etale.BC7p

private theorem assemble {𝒟 : Type*} [Category* 𝒟]
    {o0 o1 o2 o3 o4 o5 o6 q1 q2 q3 q4 q6 r1 r2 r3 r4 r5 r6 r7 : 𝒟}
    {a1 : o0 ⟶ o1} {a2 : o1 ⟶ o2} {a3 : o2 ⟶ o3} {a4 : o3 ⟶ o4} {a5 : o4 ⟶ o5} {cv : o5 ⟶ o6}
    {b1 : o0 ⟶ r1} {b2 : r1 ⟶ r2} {b3 : r2 ⟶ r3} {b4 : r3 ⟶ r4} {b5 : r4 ⟶ r5} {b6 : r5 ⟶ r6}
    {b7 : r6 ⟶ r7} {b8 : r7 ⟶ o6}
    {m4 : r2 ⟶ q1} {x3 : q1 ⟶ r4} {m3 : r1 ⟶ q2} {x2 : q2 ⟶ q1} {bcP : o1 ⟶ q2}
    {y5 : q1 ⟶ q3} {y3 : q3 ⟶ r5} {z1 : q2 ⟶ q4} {z2 : q4 ⟶ q3} {w1 : o2 ⟶ q4}
    {bc : o3 ⟶ q6} {c1 : q3 ⟶ q6} {pc : q6 ⟶ r6}
    (N1 : b3 ≫ b4 = m4 ≫ x3) (N2 : b2 ≫ m4 = m3 ≫ x2) (L1 : b1 ≫ m3 = a1 ≫ bcP)
    (N3 : x3 ≫ b5 = y5 ≫ y3) (K1 : x2 ≫ y5 = z1 ≫ z2) (N4 : bcP ≫ z1 = a2 ≫ w1)
    (L2 : a3 ≫ bc = w1 ≫ z2 ≫ c1) (N5 : c1 ≫ pc = y3 ≫ b6)
    (K3 : a4 ≫ a5 ≫ cv = bc ≫ pc ≫ b7 ≫ b8) :
    a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ cv = b1 ≫ b2 ≫ b3 ≫ b4 ≫ b5 ≫ b6 ≫ b7 ≫ b8 := by
  rw [reassoc_of% N1, reassoc_of% N3, reassoc_of% N2, reassoc_of% K1, reassoc_of% L1,
    reassoc_of% N4, ← reassoc_of% N5, ← reassoc_of% L2, K3]

set_option backward.isDefEq.respectTransparency.types false in

private theorem core {S P S' P' : Scheme.{0}} (j : S ⟶ P) (p : P ⟶ S) (j' : S' ⟶ P') (p' : P' ⟶ S')
    [IsOpenImmersion j] [IsClosedImmersion j] [IsOpenImmersion j'] [IsClosedImmersion j']
    (h : j ≫ p = 𝟙 S) (h' : j' ≫ p' = 𝟙 S') {i : P' ⟶ P} {u v : S' ⟶ S}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
    (F : SmallEtaleAbelianSheaf S) (F' : SmallEtaleAbelianSheaf S')
    (cu : (smallEtalePullback u).obj F ⟶ F') (cv : (smallEtalePullback v).obj F ⟶ F')
    (hk3 : (smallEtalePullback v).map
        ((eqToIso (congrArg (fun f => smallEtalePushforward f) h)).hom.app F ≫
          (smallEtalePushforwardId S).hom.app F) ≫ cv =
      (bcMap (hJ.paste_vert hP)).app F ≫ (smallEtalePushforward (j' ≫ p')).map cu ≫
        (eqToIso (congrArg (fun f => smallEtalePushforward f) h')).hom.app F' ≫
          (smallEtalePushforwardId S').hom.app F') :
    (smallEtalePullback v).map
        ((higherDirectImageZeroIso p).hom.app ((shriek j).obj F) ≫
          (smallEtalePushforward p).map ((clopenIso j).hom.app F) ≫
            (smallEtalePushforwardComp j p).hom.app F ≫
              (eqToIso (congrArg (fun f => smallEtalePushforward f) h)).hom.app F ≫
                (smallEtalePushforwardId S).hom.app F ≫ 𝟙 F) ≫ cv =
      higherDirectImageBaseChange hP 0 ((shriek j).obj F) ≫
        (higherDirectImage p' 0).map ((shriekCartesianIso j i u j' hJ).hom.app F) ≫
          (higherDirectImage p' 0).map ((shriek j').map cu) ≫
            (higherDirectImageZeroIso p').hom.app ((shriek j').obj F') ≫
              (smallEtalePushforward p').map ((clopenIso j').hom.app F') ≫
                (smallEtalePushforwardComp j' p').hom.app F' ≫
                  (eqToIso (congrArg (fun f => smallEtalePushforward f) h')).hom.app F' ≫
                    (smallEtalePushforwardId S').hom.app F' ≫ 𝟙 F' := by
  simp only [Functor.id_obj, Category.comp_id]
  have N1 : (higherDirectImage p' 0).map ((shriek j').map cu) ≫
      (higherDirectImageZeroIso p').hom.app ((shriek j').obj F') =
        (higherDirectImageZeroIso p').hom.app ((shriek j').obj ((smallEtalePullback u).obj F)) ≫
          (smallEtalePushforward p').map ((shriek j').map cu) :=
    (higherDirectImageZeroIso p').hom.naturality _
  have N2 : (higherDirectImage p' 0).map ((shriekCartesianIso j i u j' hJ).hom.app F) ≫
      (higherDirectImageZeroIso p').hom.app ((shriek j').obj ((smallEtalePullback u).obj F)) =
        (higherDirectImageZeroIso p').hom.app ((smallEtalePullback i).obj ((shriek j).obj F)) ≫
          (smallEtalePushforward p').map ((shriekCartesianIso j i u j' hJ).hom.app F) :=
    (higherDirectImageZeroIso p').hom.naturality _
  have L1 : higherDirectImageBaseChange hP 0 ((shriek j).obj F) ≫
      (higherDirectImageZeroIso p').hom.app ((smallEtalePullback i).obj ((shriek j).obj F)) =
        (smallEtalePullback v).map ((higherDirectImageZeroIso p).hom.app ((shriek j).obj F)) ≫
          (bcMap hP).app ((shriek j).obj F) :=
    WeilConjectures.TraceFormula.Proj.higherDirectImageBaseChange_zero hP
  have N3 : (smallEtalePushforward p').map ((shriek j').map cu) ≫
      (smallEtalePushforward p').map ((clopenIso j').hom.app F') =
        (smallEtalePushforward p').map ((clopenIso j').hom.app ((smallEtalePullback u).obj F)) ≫
          (smallEtalePushforward p').map ((smallEtalePushforward j').map cu) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1
    exact (clopenIso j').hom.naturality cu
  have K1 : (smallEtalePushforward p').map ((shriekCartesianIso j i u j' hJ).hom.app F) ≫
      (smallEtalePushforward p').map ((clopenIso j').hom.app ((smallEtalePullback u).obj F)) =
        (smallEtalePushforward p').map ((smallEtalePullback i).map ((clopenIso j).hom.app F)) ≫
          (smallEtalePushforward p').map ((bcMap hJ).app F) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1
    exact (clopenIso_baseChange j j' hJ F).symm
  have N4 : (bcMap hP).app ((shriek j).obj F) ≫
      (smallEtalePushforward p').map ((smallEtalePullback i).map ((clopenIso j).hom.app F)) =
        (smallEtalePullback v).map ((smallEtalePushforward p).map ((clopenIso j).hom.app F)) ≫
          (bcMap hP).app ((smallEtalePushforward j).obj F) :=
    ((bcMap hP).naturality ((clopenIso j).hom.app F)).symm
  have L2 : (smallEtalePullback v).map ((smallEtalePushforwardComp j p).hom.app F) ≫
      (bcMap (hJ.paste_vert hP)).app F =
        (bcMap hP).app ((smallEtalePushforward j).obj F) ≫
          (smallEtalePushforward p').map ((bcMap hJ).app F) ≫
            (smallEtalePushforwardComp j' p').hom.app ((smallEtalePullback u).obj F) :=
    WeilConjectures.PoincareDuality.TraceFK.bcMap_paste_vert_six hJ hP F
  have N5 : (smallEtalePushforwardComp j' p').hom.app ((smallEtalePullback u).obj F) ≫
      (smallEtalePushforward (j' ≫ p')).map cu =
        (smallEtalePushforward p').map ((smallEtalePushforward j').map cu) ≫
          (smallEtalePushforwardComp j' p').hom.app F' :=
    ((smallEtalePushforwardComp j' p').hom.naturality cu).symm
  rw [CategoryTheory.Functor.map_comp, Category.assoc] at hk3
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  exact assemble N1 N2 L1 N3 K1 N4 L2 N5 hk3

set_option backward.isDefEq.respectTransparency.types false in

private theorem core_sys {C : Type} [Category C] {S P S' P' : Scheme.{0}} (j : S ⟶ P) (p : P ⟶ S)
    (j' : S' ⟶ P') (p' : P' ⟶ S')
    [IsOpenImmersion j] [IsClosedImmersion j] [IsOpenImmersion j'] [IsClosedImmersion j']
    (h : j ≫ p = 𝟙 S) (h' : j' ≫ p' = 𝟙 S') {i : P' ⟶ P} {u v : S' ⟶ S}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
    (D : C ⥤ SmallEtaleAbelianSheaf S) (D' : C ⥤ SmallEtaleAbelianSheaf S') (ν : C)
    (cu : (smallEtalePullback u).obj (D.obj ν) ⟶ D'.obj ν)
    (cv : (smallEtalePullback v).obj (D.obj ν) ⟶ D'.obj ν)
    (X : D ⋙ RfShriek.higher j p 0 ⋙ smallEtalePullback v ⟶ D' ⋙ RfShriek.higher j' p' 0)
    (hX : X.app ν = (higherShriekBaseChange j p j' p' hJ hP 0).app (D.obj ν) ≫
      (RfShriek.higher j' p' 0).map cu)
    (hk3 : (smallEtalePullback v).map
        ((eqToIso (congrArg (fun f => smallEtalePushforward f) h)).hom.app (D.obj ν) ≫
          (smallEtalePushforwardId S).hom.app (D.obj ν)) ≫ cv =
      (bcMap (hJ.paste_vert hP)).app (D.obj ν) ≫ (smallEtalePushforward (j' ≫ p')).map cu ≫
        (eqToIso (congrArg (fun f => smallEtalePushforward f) h')).hom.app (D'.obj ν) ≫
          (smallEtalePushforwardId S').hom.app (D'.obj ν)) :
    (smallEtalePullback v).map ((Functor.isoWhiskerLeft D
        (Functor.isoWhiskerLeft _ (higherDirectImageZeroIso p) ≪≫
          Functor.isoWhiskerRight (clopenIso j) _ ≪≫ smallEtalePushforwardComp j p ≪≫
            eqToIso (congrArg (fun f ↦ smallEtalePushforward f) h) ≪≫ smallEtalePushforwardId _ :
            RfShriek.higher j p 0 ≅ 𝟭 _) ≪≫
          Functor.rightUnitor _).hom.app ν) ≫ cv =
      X.app ν ≫
        (Functor.isoWhiskerLeft D'
          (Functor.isoWhiskerLeft _ (higherDirectImageZeroIso p') ≪≫
            Functor.isoWhiskerRight (clopenIso j') _ ≪≫ smallEtalePushforwardComp j' p' ≪≫
              eqToIso (congrArg (fun f ↦ smallEtalePushforward f) h') ≪≫ smallEtalePushforwardId _ :
            RfShriek.higher j' p' 0 ≅ 𝟭 _) ≪≫
            Functor.rightUnitor _).hom.app ν := by
  rw [hX, higherShriekBaseChange_app]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.rightUnitor_hom_app, Functor.comp_map, Category.assoc]
  exact core j p j' p' h h' hJ hP (D.obj ν) (D'.obj ν) cu cv hk3

set_option backward.isDefEq.respectTransparency.types false in

private theorem point_eq (ℓ : ℕ) [Fact ℓ.Prime] {S P : Scheme.{0}} (j : S ⟶ P) [IsOpenImmersion j]
    [IsClosedImmersion j] (p : P ⟶ S) [IsProper p] (h : j ≫ p = 𝟙 S) :
    relativeAffineTopPoint ℓ j p h = Functor.isoWhiskerLeft (CurveTr.Dsh ℓ S)
      (Functor.isoWhiskerLeft _ (higherDirectImageZeroIso p) ≪≫
        Functor.isoWhiskerRight (clopenIso j) _ ≪≫ smallEtalePushforwardComp j p ≪≫
          eqToIso (congrArg (fun f ↦ smallEtalePushforward f) h) ≪≫ smallEtalePushforwardId _ :
        RfShriek.higher j p 0 ≅ 𝟭 _) ≪≫ Functor.rightUnitor _ := rfl

private theorem app_Dsh {D : Type*} [Category* D] (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{0}}
    {F G : SmallEtaleAbelianSheaf X ⥤ D} (α : F ⟶ G) (ν : ℕ) :
    α.app ((CurveTr.Dsh ℓ X).obj ν) = α.app (const X ((CurveTr.Lseq ℓ).obj ν)) := rfl

end WeilConjectures.Etale.BC7p

namespace WeilConjectures.Etale

open BC7p

set_option backward.isDefEq.respectTransparency.types false in

/-- The degree-zero top trace of a section commutes with base change -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {S P S' P' : Scheme.{0}}
    (j : S ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p] (h : j ≫ p = 𝟙 S)
    (j' : S' ⟶ P') [IsOpenImmersion j'] (p' : P' ⟶ S') [IsProper p'] (h' : j' ≫ p' = 𝟙 S')
    {i : P' ⟶ P} {u v : S' ⟶ S} (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v) (ν : ℕ) :
    (smallEtalePullback v).map ((relativeAffineTopPoint ℓ j p h).hom.app ν) ≫
        (constIso v ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ j p j' p' hJ hP 0).app ν ≫
        (relativeAffineTopPoint ℓ j' p' h').hom.app ν := by
  have : IsClosedImmersion (j ≫ p) := h.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 S))
  have : IsClosedImmersion j := IsClosedImmersion.of_comp j p
  have : IsClosedImmersion (j' ≫ p') := h'.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 S'))
  have : IsClosedImmersion j' := IsClosedImmersion.of_comp j' p'
  have hk3 := pushforwardId_baseChange_const (j ≫ p) (j' ≫ p') h h' (hJ.paste_vert hP)
    ((CurveTr.Lseq ℓ).obj ν)
  rw [← app_Dsh ℓ (eqToIso (congrArg (fun g => smallEtalePushforward g) h)).hom ν,
    ← app_Dsh ℓ (smallEtalePushforwardId S).hom ν, ← app_Dsh ℓ (bcMap (hJ.paste_vert hP)) ν,
    ← app_Dsh ℓ (eqToIso (congrArg (fun g => smallEtalePushforward g) h')).hom ν,
    ← app_Dsh ℓ (smallEtalePushforwardId S').hom ν] at hk3
  rw [point_eq ℓ j p h, point_eq ℓ j' p' h']
  exact core_sys j p j' p' h h' hJ hP (CurveTr.Dsh ℓ S) (CurveTr.Dsh ℓ S') ν
    (constIso u ((CurveTr.Lseq ℓ).obj ν)).hom (constIso v ((CurveTr.Lseq ℓ).obj ν)).hom
    (higherShriekBaseChangeLevels ℓ j p j' p' hJ hP 0)
    (higherShriekBaseChangeLevels_app ℓ j p j' p' hJ hP 0 ν) hk3

end WeilConjectures.Etale
end

end
