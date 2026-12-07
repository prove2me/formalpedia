-- Prove2me | solution 1 for WeilConjectures.CurveTrace.globalSections_baseChange_square
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:00:38.304911+00:00
-- url     : https://prove2.me/submissions/5bc97fca-52ef-4ed6-83b3-5ff8680ba7d6

import Mathlib
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_75.hex_aa.Def_WeilConjectures_CurveTrace_PerfectNativeGlobalSectionsEvaluation
import Definitions.hex_8b.hex_13.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSections
import Theorems.hex_ff.hex_d0.Thm_WeilConjectures_CurveTrace_pullback_constant_homEquiv

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.globalSections_baseChange_square`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite AddCommGrpCat
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} (F : SmallEtaleAbelianSheaf X)

theorem nativeGlobalSectionsEquiv_apply
    (x : ToType (CompactSupportModel.sectionsFunctor.obj F)) :
    nativeGlobalSectionsEquiv F x =
      ((constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} terminalIsTerminal).homEquiv
        (AddCommGrpCat.of (ULift.{1} ℤ)) F x) (ULift.up 1) := by rfl

end WeilConjectures.CurveTrace
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : X ⟶ Y) (F : SmallEtaleAbelianSheaf Y)
  (x : ToType (CompactSupportModel.sectionsFunctor.obj F))

theorem sectionsPullback_apply :
    (Godement.sectionsPullback f).app F x =
      (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv ≫ (smallEtalePullback f).map x := by rfl

set_option maxHeartbeats 600000 in
theorem nativeGlobalSectionsEquiv_pullback :
    nativeGlobalSectionsEquiv ((smallEtalePullback f).obj F) ((Godement.sectionsPullback f).app F x) =
    ((smallEtalePullback f).obj F).obj.map (PreservesTerminal.iso (smallEtaleBaseChange f)).inv.op
      (((smallEtalePullbackPushforwardAdjunction f).unit.app F).hom.app
        (op (⊤_ SmallEtaleSite Y)) (nativeGlobalSectionsEquiv F x)) := by
  have h := ConcreteCategory.congr_hom
    (pullback_constant_homEquiv f (AddCommGrpCat.of (ULift.{1} ℤ)) F x) (ULift.up 1)
  rw [nativeGlobalSectionsEquiv_apply, sectionsPullback_apply, nativeGlobalSectionsEquiv_apply]
  simp only [smallEtalePushforwardTerminalSectionsIso, NatIso.ofComponents_hom_app,
    Functor.mapIso_hom, Iso.symm_hom, Iso.op_hom, ConcreteCategory.comp_apply] at h
  convert h using 1 <;> rfl
end WeilConjectures.CurveTrace
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
private theorem homEquiv_leftAdjointUniq_hom_comp
    {C D : Type*} [Category* C] [Category* D]
    {L L' : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) (b : L' ⊣ R)
    {A : C} {B : D} (x : L'.obj A ⟶ B) :
    a.homEquiv A B ((a.leftAdjointUniq b).hom.app A ≫ x) = b.homEquiv A B x := by
  rw [a.homEquiv_naturality_right, a.homEquiv_leftAdjointUniq_hom_app, b.homEquiv_unit]

variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  (A : Ab.{1}) (F : SmallEtaleAbelianSheaf X) (x : const X A ⟶ F)

theorem pushforward_constant_homEquiv :
    (constantSheafAdj (smallEtaleSiteTopology Y) Ab.{1} terminalIsTerminal).homEquiv A
      ((smallEtalePushforward f).obj F)
      ((smallEtalePullbackPushforwardAdjunction f).homEquiv _ F ((constIso f A).hom ≫ x)) =
    (constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} terminalIsTerminal).homEquiv A F x ≫
      (smallEtalePushforwardTerminalSectionsIso f).inv.app F := by
  let a := ((constantSheafAdj (smallEtaleSiteTopology Y) Ab.{1} terminalIsTerminal).comp
    (smallEtalePullbackPushforwardAdjunction f)).ofNatIsoRight
      (smallEtalePushforwardTerminalSectionsIso f)
  let b := constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} terminalIsTerminal
  apply (cancel_mono ((smallEtalePushforwardTerminalSectionsIso f).hom.app F)).1
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have h := homEquiv_leftAdjointUniq_hom_comp a b x
  dsimp only [a, b] at h
  rw [Adjunction.homEquiv_ofNatIsoRight_apply] at h
  convert h using 1 <;> rfl

theorem pushforwardGlobalSectionsIso_apply
    (x : ToType (CompactSupportModel.sectionsFunctor.obj F)) :
    (pushforwardGlobalSectionsIso f F).hom x =
      (smallEtalePullbackPushforwardAdjunction f).homEquiv _ F
        ((constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).hom ≫ x) := by rfl

theorem nativeGlobalSectionsEquiv_pushforward
    (x : ToType (CompactSupportModel.sectionsFunctor.obj F)) :
    nativeGlobalSectionsEquiv ((smallEtalePushforward f).obj F) ((pushforwardGlobalSectionsIso f F).hom x) =
    F.obj.map (PreservesTerminal.iso (smallEtaleBaseChange f)).hom.op
      (nativeGlobalSectionsEquiv F x) := by
  have h := ConcreteCategory.congr_hom
    (pushforward_constant_homEquiv f (AddCommGrpCat.of (ULift.{1} ℤ)) F x) (ULift.up 1)
  rw [nativeGlobalSectionsEquiv_apply, pushforwardGlobalSectionsIso_apply, nativeGlobalSectionsEquiv_apply]
  simp only [smallEtalePushforwardTerminalSectionsIso, NatIso.ofComponents_inv_app,
    Functor.mapIso_inv, Iso.symm_inv, Iso.op_inv, ConcreteCategory.comp_apply] at h
  convert h using 1 <;> rfl
end WeilConjectures.CurveTrace
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem nativeGlobalSectionsEquiv_naturality {X : Scheme.{0}}
    {F H : SmallEtaleAbelianSheaf X} (a : F ⟶ H)
    (x : ToType (CompactSupportModel.sectionsFunctor.obj F)) :
    nativeGlobalSectionsEquiv H (CompactSupportModel.sectionsFunctor.map a x) =
      a.hom.app (op (⊤_ SmallEtaleSite X)) (nativeGlobalSectionsEquiv F x) := rfl

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X}
  {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (h : IsPullback g' f' f g)
  (G : SmallEtaleAbelianSheaf Y)

set_option maxHeartbeats 600000 in
/-- Global sections and the base change map -/
theorem _root_.solution :
    (pushforwardGlobalSectionsIso f G).hom ≫
      (Godement.sectionsPullback g).app ((smallEtalePushforward f).obj G) ≫
        CompactSupportModel.sectionsFunctor.map ((bcMap h).app G) =
    (Godement.sectionsPullback g').app G ≫
      (pushforwardGlobalSectionsIso f' ((smallEtalePullback g').obj G)).hom := by
  ext x
  apply (nativeGlobalSectionsEquiv _).injective
  change nativeGlobalSectionsEquiv _
      (CompactSupportModel.sectionsFunctor.map ((bcMap h).app G)
        ((Godement.sectionsPullback g).app ((smallEtalePushforward f).obj G)
          ((pushforwardGlobalSectionsIso f G).hom x))) =
    nativeGlobalSectionsEquiv _ ((pushforwardGlobalSectionsIso f' ((smallEtalePullback g').obj G)).hom
      ((Godement.sectionsPullback g').app G x))
  rw [nativeGlobalSectionsEquiv_naturality]
  simp only [Functor.comp_obj]
  have hp₁ := nativeGlobalSectionsEquiv_pullback g ((smallEtalePushforward f).obj G)
    ((pushforwardGlobalSectionsIso f G).hom x)
  have hp₂ := nativeGlobalSectionsEquiv_pushforward f G x
  have hp₃ := nativeGlobalSectionsEquiv_pushforward f' ((smallEtalePullback g').obj G)
    ((Godement.sectionsPullback g').app G x)
  have hp₄ := nativeGlobalSectionsEquiv_pullback g' G x
  erw [hp₁, hp₂, hp₃, hp₄]
  let P := (smallEtalePullback g').obj G
  let B := (bcMap h).app G
  let Tg := PreservesTerminal.iso (smallEtaleBaseChange g)
  let Tf := PreservesTerminal.iso (smallEtaleBaseChange f)
  let Tg' := PreservesTerminal.iso (smallEtaleBaseChange g')
  let Tf' := PreservesTerminal.iso (smallEtaleBaseChange f')
  let a := ((smallEtalePullbackPushforwardAdjunction g).unit.app ((smallEtalePushforward f).obj G)).hom.app
    (op (⊤_ SmallEtaleSite X))
  let a' := ((smallEtalePullbackPushforwardAdjunction g').unit.app G).hom.app
    (op (⊤_ SmallEtaleSite Y))
  let y := nativeGlobalSectionsEquiv G x
  have hB := ConcreteCategory.congr_hom (B.hom.naturality Tg.inv.op)
    (a (G.obj.map Tf.hom.op y))
  simp only [ConcreteCategory.comp_apply] at hB
  have hbc := bcMap_transpose_apply h G (⊤_ SmallEtaleSite X) (G.obj.map Tf.hom.op y)
  have hu := ConcreteCategory.congr_hom
    (((smallEtalePullbackPushforwardAdjunction g').unit.app G).hom.naturality Tf.hom.op) y
  simp only [ConcreteCategory.comp_apply] at hu
  change B.hom.app (op (⊤_ SmallEtaleSite X'))
      (((smallEtalePullback g).obj ((smallEtalePushforward f).obj G)).obj.map Tg.inv.op
        (a (G.obj.map Tf.hom.op y))) =
    P.obj.map Tf'.hom.op (P.obj.map Tg'.inv.op (a' y))
  erw [hB, ← hbc, hu]
  let mL : (smallEtaleBaseChange f').obj (⊤_ SmallEtaleSite X') ⟶
      (smallEtaleBaseChange g').obj (⊤_ SmallEtaleSite Y) :=
    (smallEtaleBaseChange f').map Tg.inv ≫ (bcTau h).app (⊤_ SmallEtaleSite X) ≫
      (smallEtaleBaseChange g').map Tf.hom
  let mR : (smallEtaleBaseChange f').obj (⊤_ SmallEtaleSite X') ⟶
      (smallEtaleBaseChange g').obj (⊤_ SmallEtaleSite Y) := Tf'.hom ≫ Tg'.inv
  have ht : IsTerminal ((smallEtaleBaseChange g').obj (⊤_ SmallEtaleSite Y)) :=
    IsTerminal.ofIso terminalIsTerminal Tg'.symm
  have he := congrArg (fun m => P.obj.map m.op (a' y)) (ht.hom_ext mL mR)
  simp only [mL, mR, op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at he
  convert he using 1 <;> rfl

end WeilConjectures.CurveTrace
end

end
