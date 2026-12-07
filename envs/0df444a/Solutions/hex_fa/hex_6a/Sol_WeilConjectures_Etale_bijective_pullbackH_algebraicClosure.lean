-- Prove2me | solution 1 for WeilConjectures.Etale.bijective_pullbackH_algebraicClosure
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:11:10.715882+00:00
-- url     : https://prove2.me/submissions/59db2a3d-f57e-4a08-bea3-50a4f1d22791

import Mathlib
import Definitions.hex_72.hex_2b.Def_WeilConjectures_HigherDirectImage_CurveDivMV
import Theorems.hex_01.hex_04.Thm_WeilConjectures_HigherDirectImage_Res_bijective_res_of_universalHomeo

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.bijective_pullbackH_algebraicClosure`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

section P1

universe u

open CategoryTheory.Abelian Opposite

namespace WeilConjectures.HigherDirectImage.Res
open WeilConjectures.Etale
open private smallEtalePullbackConstantAdjunction from Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback

section FreeNormalization
variable {C : Type (u + 1)} [catC : Category.{u} C]
    (J : GrothendieckTopology C) [sheafifyC : HasSheafify J Ab.{u + 1}]

private theorem extension_free_first_postcomp {U : C} {F G : Sheaf J Ab.{u + 1}}
    (a : freeSheaf J U ⟶ F) (f : F ⟶ G) :
    homFreeEquiv₁ J U G (a ≫ f) = homFreeEquiv₁ J U F a ≫ f.hom :=
  Adjunction.homEquiv_naturality_right _ _ _

private theorem extension_free_second_postcomp {U : C} {F G : Cᵒᵖ ⥤ Ab.{u + 1}}
    (a : freePresheaf U ⟶ F) (f : F ⟶ G) :
    homFreeEquiv₂ U G (a ≫ f) =
      homFreeEquiv₂ U F a ≫ CategoryTheory.Functor.whiskerRight f (forget Ab) :=
  Adjunction.homEquiv_naturality_right _ _ _

private theorem extension_free_postcomp {U : C} {F G : Sheaf J Ab.{u + 1}} (α : freeSheaf J U ⟶ F)
    (φ : F ⟶ G) :
    homFreeSheafEquiv J U G (α ≫ φ) = φ.hom.app (op U) (homFreeSheafEquiv J U F α) := by
  simp only [homFreeSheafEquiv, Equiv.trans_apply, extension_free_first_postcomp, extension_free_second_postcomp,
    uliftYonedaEquiv_comp]
  rfl

private theorem extension_free_restrict {U U' : C} (g : U ⟶ U') {F : Sheaf J Ab.{u + 1}}
    (α : freeSheaf J U' ⟶ F) :
    homFreeSheafEquiv J U F ((freeSheafFunctor J).map g ≫ α) =
      F.obj.map g.op (homFreeSheafEquiv J U' F α) := by
  simp only [homFreeSheafEquiv, Equiv.trans_apply, homFreeEquiv₁, homFreeEquiv₂]
  erw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left]
  exact (uliftYonedaEquiv_naturality (F := F.obj ⋙ forget Ab) _ g.op).symm

end FreeNormalization

private theorem extension_free_push_postcomp
    {C : Type (u + 1)} [catC : Category.{u} C]
    {D : Type (u + 1)} [catD : Category.{u} D]
    (J : GrothendieckTopology C) (J' : GrothendieckTopology D)
    [sheafifyC : HasSheafify J Ab.{u + 1}] [sheafifyD : HasSheafify J' Ab.{u + 1}]
    (P : D ⥤ C) [continuousP : P.IsContinuous J' J]
    (W : D) {Z Z' : Sheaf J Ab.{u + 1}} (b : freeSheaf J (P.obj W) ⟶ Z)
    (a : Z ⟶ Z') :
    homFreePush J J' P W Z' (b ≫ a) =
      homFreePush J J' P W Z b ≫ (P.sheafPushforwardContinuous Ab.{u + 1} J' J).map a := by
  apply (homFreeSheafEquiv J' W _).injective
  simp only [homFreePush, Equiv.coe_fn_mk, Equiv.apply_symm_apply, extension_free_postcomp]
  rfl

private theorem extension_free_left_adj_hom
    {C : Type (u + 1)} [catC : Category.{u} C]
    {D : Type (u + 1)} [catD : Category.{u} D]
    (J : GrothendieckTopology C) (J' : GrothendieckTopology D)
    [sheafifyC : HasSheafify J Ab.{u + 1}] [sheafifyD : HasSheafify J' Ab.{u + 1}]
    (P : D ⥤ C) [continuousP : P.IsContinuous J' J]
    {L : Sheaf J' Ab.{u + 1} ⥤ Sheaf J Ab.{u + 1}}
    (adj : L ⊣ P.sheafPushforwardContinuous Ab.{u + 1} J' J)
    (W : D) {Z : Sheaf J Ab.{u + 1}} (b : freeSheaf J (P.obj W) ⟶ Z) :
    adj.homEquiv _ _ ((leftAdjFreeIso J J' P adj W).hom ≫ b) = homFreePush J J' P W Z b := by
  change adj.homEquiv _ _
    ((adj.homEquiv _ _).symm (homFreePush J J' P W _ (𝟙 _)) ≫ b) = _
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
    ← extension_free_push_postcomp, Category.id_comp]

private theorem extension_free_pullback {X Z : Scheme.{0}} (i : Z ⟶ X) (W : X.Etale) {F : SmallEtaleAbelianSheaf X}
    (φ : freeSheaf (smallEtaleSiteTopology X) W ⟶ F) :
    homFreeSheafEquiv _ _ _ ((pullbackFreeIso i W).inv ≫ (smallEtalePullback i).map φ) =
      ((smallEtalePullbackPushforwardAdjunction i).unit.app F).hom.app (op W)
        (homFreeSheafEquiv _ _ _ φ) := by
  have h1 := extension_free_left_adj_hom (smallEtaleSiteTopology Z) (smallEtaleSiteTopology X)
    (smallEtaleBaseChange i) (smallEtalePullbackPushforwardAdjunction i) W
    ((pullbackFreeIso i W).inv ≫ (smallEtalePullback i).map φ)
  rw [Iso.hom_inv_id_assoc, Adjunction.homEquiv_unit] at h1
  have hn := (smallEtalePullbackPushforwardAdjunction i).unit_naturality φ
  have h1' := hn.symm.trans h1
  have h2 : homFreeSheafEquiv _ W _
      (homFreePush (smallEtaleSiteTopology Z) (smallEtaleSiteTopology X)
        (smallEtaleBaseChange i) W _
        ((pullbackFreeIso i W).inv ≫ (smallEtalePullback i).map φ)) =
      homFreeSheafEquiv _ _ _ ((pullbackFreeIso i W).inv ≫ (smallEtalePullback i).map φ) :=
    Equiv.apply_symm_apply _ _
  exact h2.symm.trans ((congrArg (homFreeSheafEquiv _ W _) h1'.symm).trans
    (extension_free_postcomp _ φ _))

private theorem extension_constant_unit {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) (A : Ab.{1}) :
    (constantSheafAdj (smallEtaleSiteTopology Y) Ab.{1} terminalIsTerminal).homEquiv A _ (betaConst g A) ≫
        (smallEtalePushforwardTerminalSectionsIso g).hom.app (const Y' A) =
      (constantSheafAdj (smallEtaleSiteTopology Y') Ab.{1} terminalIsTerminal).unit.app A := by
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app (smallEtalePullbackConstantAdjunction g)
    (constantSheafAdj (smallEtaleSiteTopology Y') Ab.{1} terminalIsTerminal) A
  change (smallEtalePullbackConstantAdjunction g).homEquiv _ _ (constIso g A).hom = _ at h
  rw [← h]
  unfold smallEtalePullbackConstantAdjunction
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
  rfl

private theorem extension_constant_sections {X : Scheme.{0}} {T : SmallEtaleSite X} (hT : IsTerminal T) (A : Ab.{1})
    (F : SmallEtaleAbelianSheaf X) (f : const X A ⟶ F) :
    (constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} hT).homEquiv A F f =
      (constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} terminalIsTerminal).homEquiv A F f ≫ F.obj.map (terminal.from T).op := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  change (toSheafify _ _).app (op T) ≫ f.hom.app (op T) =
    ((toSheafify _ _).app (op (⊤_ _)) ≫ f.hom.app (op (⊤_ _))) ≫ F.obj.map (terminal.from T).op
  have h2 := (toSheafify (smallEtaleSiteTopology X) ((Functor.const _).obj A)).naturality
    (terminal.from T).op
  simp only [Functor.const_obj_map, Category.id_comp] at h2
  have h1 := f.hom.naturality (terminal.from T).op
  refine (congrArg (· ≫ f.hom.app (op T)) h2).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (_ ≫ ·) h1

private theorem extension_degree_zero {X : Scheme.{0}} {T : SmallEtaleSite X} (hT : IsTerminal T)
    (F : SmallEtaleAbelianSheaf X) (f : const X (AddCommGrpCat.of (ULift ℤ)) ⟶ F) :
    Sheaf.H.equiv₀ F hT (Ext.mk₀ f) =
      (constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} hT).homEquiv _ F f (ULift.up 1) := by
  have h : Ext.addEquiv₀ (Ext.mk₀ f) = f := (Ext.mk₀_bijective _ _).1 (Ext.mk₀_addEquiv₀_apply _)
  simp only [Sheaf.H.equiv₀, AddEquiv.trans_apply, h, Adjunction.homAddEquiv_apply,
    AddCommGrpCat.uliftZMultiplesAddEquiv_apply]
  rw [AddEquiv.symm_apply_eq]
  ext ⟨n⟩
  simp only [uliftZMultiplesHom, AddCommGrpCat.homAddEquiv]
  conv_lhs => rw [show (⟨n⟩ : ULift ℤ) = n • (⟨1⟩ : ULift ℤ) from ULift.ext _ _ (by simp),
    map_zsmul]
  simp [AddEquiv.addMonoidHomCongrLeftEquiv]
  rfl

private theorem extension_constant_inv {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) {G : SmallEtaleAbelianSheaf Y'} (A : Ab.{1})
    (X : (smallEtalePullback g).obj (const Y A) ⟶ G) :
    (constantSheafAdj (smallEtaleSiteTopology Y') Ab.{1} terminalIsTerminal).homEquiv A G ((constIso g A).inv ≫ X) =
      (constantSheafAdj (smallEtaleSiteTopology Y) Ab.{1} terminalIsTerminal).homEquiv A _ ((adjG g).homEquiv _ _ X) ≫
        (smallEtalePushforwardTerminalSectionsIso g).hom.app G := by
  rw [Adjunction.homEquiv_unit (constantSheafAdj (smallEtaleSiteTopology Y') Ab.{1} terminalIsTerminal), ← extension_constant_unit g A, Category.assoc]
  erw [← (smallEtalePushforwardTerminalSectionsIso g).hom.naturality ((constIso g A).inv ≫ X)]
  rw [CategoryTheory.Functor.comp_map, ← Category.assoc, ← Adjunction.homEquiv_naturality_right]
  congr 2
  rw [betaConst, ← Adjunction.homEquiv_naturality_right, Iso.hom_inv_id_assoc]

private theorem extension_coefficient_degree_zero {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) {F : SmallEtaleAbelianSheaf Y} {G : SmallEtaleAbelianSheaf Y'}
    (β : F ⟶ (smallEtalePushforward g).obj G) {T : SmallEtaleSite Y} (hT : IsTerminal T)
    {T' : SmallEtaleSite Y'} (hT' : IsTerminal T') (u : T' ⟶ (smallEtaleBaseChange g).obj T)
    (e : F.H 0) :
    Sheaf.H.equiv₀ G hT' (pullbackCoeff g β 0 e) =
      G.obj.map u.op (β.hom.app (op T) (Sheaf.H.equiv₀ F hT e)) := by
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 e
  have hpc : pullbackCoeff g β 0 (Ext.mk₀ f) =
      Ext.mk₀ ((constIso g (AddCommGrpCat.of (ULift ℤ))).inv ≫ (smallEtalePullback g).map f ≫
        flat g β) := by
    simp [pullbackCoeff, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  rw [hpc, extension_degree_zero, extension_degree_zero, extension_constant_sections, extension_constant_sections,
    extension_constant_inv, Adjunction.homEquiv_naturality_left, flat, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right]
  rw [extension_constant_sections hT]
  have hterm : IsTerminal ((smallEtaleBaseChange g).obj (⊤_ SmallEtaleSite Y)) :=
    terminalIsTerminal.isTerminalObj (smallEtaleBaseChange g) _
  have hmor : ((sheafSections (smallEtaleSiteTopology Y) Ab).obj (op (⊤_ SmallEtaleSite Y))).map β ≫
      (smallEtalePushforwardTerminalSectionsIso g).hom.app G ≫
        G.obj.map (terminal.from (⊤_ SmallEtaleSite Y')).op ≫ G.obj.map (terminal.from T').op =
      F.obj.map (terminal.from T).op ≫ β.hom.app (op T) ≫ G.obj.map u.op := by
    rw [← Category.assoc (F.obj.map _)]
    erw [β.hom.naturality]
    have key : G.obj.map (PreservesTerminal.iso (smallEtaleBaseChange g)).inv.op ≫
        G.obj.map (terminal.from (⊤_ SmallEtaleSite Y')).op ≫ G.obj.map (terminal.from T').op =
        G.obj.map ((smallEtaleBaseChange g).map (terminal.from T)).op ≫ G.obj.map u.op := by
      rw [← G.obj.map_comp, ← G.obj.map_comp, ← G.obj.map_comp, ← op_comp, ← op_comp, ← op_comp]
      congr 2
      exact hterm.hom_ext _ _
    exact (congrArg (β.hom.app (op (⊤_ SmallEtaleSite Y)) ≫ ·) key).trans (Category.assoc _ _ _).symm
  simp only [Category.assoc] at hmor ⊢
  rw [hmor]
  rfl

private theorem extension_free_generator_evaluation {X : Scheme.{0}}
    (U : X.Etale) (F : SmallEtaleAbelianSheaf X)
    (a : freeSheaf (smallEtaleSiteTopology X) U ⟶ F) :
    homFreeSheafEquiv _ U F a = a.hom.app (op U)
      ((toSheafify _ (freePresheaf U)).app (op U)
        (FreeAbelianGroup.of (ULift.up (𝟙 U)))) := rfl

private theorem extension_free_terminal_degree_zero {X : Scheme.{0}} (F : SmallEtaleAbelianSheaf X)
    (α : freeSheaf (smallEtaleSiteTopology X) (termObj X) ⟶ F) :
    Sheaf.H.equiv₀ F (termIsTerminal X)
        (Ext.mk₀ ((freeSheafTerminalIso _ (termIsTerminal X)).inv ≫ α)) =
      homFreeSheafEquiv _ _ F α := by
  rw [extension_degree_zero, Adjunction.homEquiv_unit]
  change α.hom.app _ (((freeSheafTerminalIso _ (termIsTerminal X)).inv.hom.app _)
    (((constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} (termIsTerminal X)).unit.app _) _)) = _
  rw [constantSheafAdj, Adjunction.comp_unit_app, extension_free_generator_evaluation]
  congr 1
  change (sheafifyMap _ (freePresheafTerminalIso (termIsTerminal X)).inv).app _
    ((toSheafify (smallEtaleSiteTopology X) ((Functor.const (SmallEtaleSite X)ᵒᵖ).obj
      (AddCommGrpCat.of (ULift.{1, 0} ℤ)))).app (op (termObj X)) (ULift.up 1)) = _
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← toSheafify_naturality,
    NatTrans.comp_app, ConcreteCategory.comp_apply]
  congr 1

open WeilConjectures.Etale.GabberAffine

private theorem extension_free_terminal_generator (X : Scheme.{0}) :
    homFreeSheafEquiv (smallEtaleSiteTopology X) (termObj X)
      (const X (AddCommGrpCat.of (ULift.{1} ℤ)))
      (freeSheafTerminalIso (smallEtaleSiteTopology X) (termIsTerminal X)).hom =
    (constantSheafAdj (smallEtaleSiteTopology X) Ab.{1}
      (termIsTerminal X)).unit.app (AddCommGrpCat.of (ULift.{1} ℤ)) (ULift.up 1) := by
  have h := extension_free_terminal_degree_zero
    (const X (AddCommGrpCat.of (ULift.{1} ℤ)))
    (freeSheafTerminalIso (smallEtaleSiteTopology X) (termIsTerminal X)).hom
  rw [Iso.inv_hom_id, extension_degree_zero, Adjunction.homEquiv_id] at h
  exact h.symm

private theorem extension_constant_terminal_unit {X Y : Scheme.{0}} (f : Y ⟶ X) :
    (const Y (AddCommGrpCat.of (ULift.{1} ℤ))).obj.map (tZ f).op
      ((betaConst f (AddCommGrpCat.of (ULift.{1} ℤ))).hom.app (op (termObj X))
        ((constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} (termIsTerminal X)).unit.app
          (AddCommGrpCat.of (ULift.{1} ℤ)) (ULift.up 1))) =
    (constantSheafAdj (smallEtaleSiteTopology Y) Ab.{1} (termIsTerminal Y)).unit.app
      (AddCommGrpCat.of (ULift.{1} ℤ)) (ULift.up 1) := by
  let Z : Ab.{1} := AddCommGrpCat.of (ULift.{1} ℤ)
  have hi : pullbackCoeff f (betaConst f Z) 0 (Ext.mk₀ (𝟙 (const X Z))) =
      Ext.mk₀ (𝟙 (const Y Z)) := by
    have hDef : pullbackH f Z 0 = pullbackCoeff f (betaConst f Z) 0 := by
      ext z
      simp only [pullbackH, pullbackCoeff, flat, betaConst, Equiv.symm_apply_apply,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← hDef]
    simp only [pullbackH, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
    change Ext.mk₀ ((constIso f Z).inv ≫ (smallEtalePullback f).map
      (𝟙 (const X Z)) ≫ (constIso f Z).hom) = Ext.mk₀ (𝟙 (const Y Z))
    congr 1
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  have h := extension_coefficient_degree_zero f (betaConst f Z) (termIsTerminal X)
    (termIsTerminal Y) (tZ f) (Ext.mk₀ (𝟙 (const X Z)))
  rw [hi, extension_degree_zero, extension_degree_zero, Adjunction.homEquiv_id, Adjunction.homEquiv_id] at h
  exact h.symm

private theorem extension_free_terminal_pullback {X Y : Scheme.{0}} (f : Y ⟶ X) :
    tau f ≫ (smallEtalePullback f).map
      (freeSheafTerminalIso (smallEtaleSiteTopology X) (termIsTerminal X)).hom ≫
      (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).hom =
    (freeSheafTerminalIso (smallEtaleSiteTopology Y) (termIsTerminal Y)).hom := by
  apply (homFreeSheafEquiv (smallEtaleSiteTopology Y) (topEtale Y)
    (const Y (AddCommGrpCat.of (ULift.{1} ℤ)))).injective
  change homFreeSheafEquiv _ _ _
    ((freeSheafFunctor _).map (tZ f) ≫
      (((pullbackFreeIso f (topEtale X)).inv ≫ (smallEtalePullback f).map
          (freeSheafTerminalIso (smallEtaleSiteTopology X) (termIsTerminal X)).hom) ≫
        (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).hom)) = _
  rw [extension_free_restrict, extension_free_postcomp,
    extension_free_pullback]
  simp only [Functor.id_obj]
  rw [extension_free_terminal_generator, extension_free_terminal_generator]
  have h := extension_constant_terminal_unit f
  rw [betaConst, Adjunction.homEquiv_unit] at h
  exact h

private def cohPb {X Y : Scheme.{0}} (g : Y ⟶ X)
    (F : SmallEtaleAbelianSheaf X) (n : ℕ) : F.H n →+ ((smallEtalePullback g).obj F).H n where
  toFun x := (Ext.mk₀ (constIso g (AddCommGrpCat.of (ULift ℤ))).inv).comp
    (x.mapExactFunctor (smallEtalePullback g)) (zero_add n)
  map_zero' := by rw [Ext.mapExactFunctor_zero, Ext.comp_zero]
  map_add' a b := by rw [Ext.mapExactFunctor_add, Ext.comp_add]

private theorem extension_restriction_square {X Y : Scheme.{0}} (g : Y ⟶ X)
    (F : SmallEtaleAbelianSheaf X) (q : ℕ) (z : F.H q) :
    GabberAffine.res g F q
      (extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology X)
        (termIsTerminal X)) F q z) =
    extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology Y)
      (termIsTerminal Y)) ((smallEtalePullback g).obj F) q
      (cohPb g F q z) := by
  let eX := freeSheafTerminalIso (smallEtaleSiteTopology X) (termIsTerminal X)
  let eY := freeSheafTerminalIso (smallEtaleSiteTopology Y) (termIsTerminal Y)
  have he : tau g ≫ (smallEtalePullback g).map eX.hom =
      eY.hom ≫ (constIso g (AddCommGrpCat.of (ULift.{1} ℤ))).inv :=
    (Iso.eq_comp_inv (constIso g (AddCommGrpCat.of (ULift.{1} ℤ)))).2
      (extension_free_terminal_pullback g)
  change (Ext.mk₀ (tau g)).comp
      (Ext.mapExactFunctor (smallEtalePullback g) ((Ext.mk₀ eX.hom).comp z (zero_add q)))
      (zero_add q) =
    (Ext.mk₀ eY.hom).comp
      ((Ext.mk₀ (constIso g (AddCommGrpCat.of (ULift.{1} ℤ))).inv).comp
        (z.mapExactFunctor (smallEtalePullback g)) (zero_add q)) (zero_add q)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, he,
    ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]

private theorem extension_cohomology_bijective {X Y : Scheme.{0}} (g : Y ⟶ X)
    [integralG : IsIntegralHom g] [radicialG : UniversallyInjective g]
    [surjectiveG : Surjective g] (F : SmallEtaleAbelianSheaf X) (q : ℕ) :
    Function.Bijective (cohPb g F q) := by
  let eX := extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology X)
    (termIsTerminal X)) F q
  let eY := extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology Y)
    (termIsTerminal Y)) ((smallEtalePullback g).obj F) q
  have hb := bijective_res_of_universalHomeo g F q
  refine ⟨?_, ?_⟩
  · intro x y h
    apply eX.injective
    apply hb.1
    rw [extension_restriction_square, extension_restriction_square, h]
  · intro z
    obtain ⟨v, hv⟩ := hb.2 (eY z)
    obtain ⟨x, hx⟩ := eX.surjective v
    refine ⟨x, eY.injective ?_⟩
    exact (extension_restriction_square g F q x).symm.trans (by change _ = eY z; rw [hx, hv])

end WeilConjectures.HigherDirectImage.Res

end P1

open WeilConjectures WeilConjectures.Etale in

/-- Étale cohomology does not change under extension from a separably closed field to its algebraic closure -/
theorem _root_.solution (K : Type) [Field K]
    [IsSepClosed K] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of K)) (A : Ab.{1}) (q : ℕ) :
    Function.Bijective (pullbackH (pullback.fst c
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))) A q) := by
  let s := WeilConjectures.HigherDirectImage.Res.specBar K
  have hint : IsIntegralHom (pullback.fst c s) := inferInstance
  have hrad : UniversallyInjective (pullback.fst c s) :=
    MorphismProperty.pullback_fst (P := @UniversallyInjective) c s inferInstance
  have hsurj : Surjective (pullback.fst c s) := inferInstance
  have hb := WeilConjectures.HigherDirectImage.Res.extension_cohomology_bijective (pullback.fst c s)
    (const X A) q
  have hφ : Function.Bijective (Sheaf.H.map (constIso (pullback.fst c s) A).hom q) := by
    refine ⟨fun a b h ↦ ?_, fun y ↦ ⟨Sheaf.H.map (constIso (pullback.fst c s) A).inv q y, ?_⟩⟩
    · have h' := congrArg (Sheaf.H.map (constIso (pullback.fst c s) A).inv q) h
      rwa [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, Iso.hom_inv_id,
        Sheaf.H.map_id_apply, Sheaf.H.map_id_apply] at h'
    · rw [← Sheaf.H.map_comp_apply, Iso.inv_hom_id, Sheaf.H.map_id_apply]
  have hMap : ∀ z : (const X A).H q,
      pullbackH (pullback.fst c s) A q z =
        Sheaf.H.map (constIso (pullback.fst c s) A).hom q
          (WeilConjectures.HigherDirectImage.Res.cohPb (pullback.fst c s) (const X A) q z) := by
    intro z
    change (CategoryTheory.Abelian.Ext.mk₀ (constIso (pullback.fst c s) (AddCommGrpCat.of (ULift ℤ))).inv).comp
      ((z.mapExactFunctor (smallEtalePullback (pullback.fst c s))).comp
        (CategoryTheory.Abelian.Ext.mk₀ (constIso (pullback.fst c s) A).hom) (add_zero q)) (zero_add q) =
      ((CategoryTheory.Abelian.Ext.mk₀ (constIso (pullback.fst c s) (AddCommGrpCat.of (ULift ℤ))).inv).comp
        (z.mapExactFunctor (smallEtalePullback (pullback.fst c s))) (zero_add q)).comp
          (CategoryTheory.Abelian.Ext.mk₀ (constIso (pullback.fst c s) A).hom) (add_zero q)
    exact (CategoryTheory.Abelian.Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add q)).symm
  have hFunction : (pullbackH (pullback.fst c s) A q : _ → _) =
      Sheaf.H.map (constIso (pullback.fst c s) A).hom q ∘
        WeilConjectures.HigherDirectImage.Res.cohPb (pullback.fst c s) (const X A) q :=
    funext hMap
  rw [hFunction]
  exact hφ.comp hb
end

end
