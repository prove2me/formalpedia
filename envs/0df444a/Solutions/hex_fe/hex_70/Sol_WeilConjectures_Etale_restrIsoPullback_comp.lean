-- Prove2me | solution 1 for WeilConjectures.Etale.restrIsoPullback_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:33:04.033963+00:00
-- url     : https://prove2.me/submissions/4c2af671-189e-4762-9732-de3f584d13af

import Mathlib
import Definitions.hex_ee.hex_83.Def_WeilConjectures_Etale_FunctorialitySections
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Theorems.hex_c5.hex_b9.Thm_WeilConjectures_TraceFormula_Glue_conj_eq_of_unit
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.restrIsoPullback_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.PullbackCoh

open WeilConjectures.TraceFormula.Glue (pullbackComp_conj_inv)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "𝒜" => smallEtalePullbackPushforwardAdjunction

section Setting

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

end Setting

theorem restrCompIso_hom_app_app {U X Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (k : X ⟶ Y)
    [IsOpenImmersion k] (G : SmallEtaleAbelianSheaf Y) (W : U.Etale) :
    ((restrCompIso j k).hom.app G).hom.app (op W) =
      G.obj.map ((etaleMapCompIso j k).inv.app W).op := by
  simp [restrCompIso]
  exact Category.comp_id _

theorem restr_obj_map {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (A : SmallEtaleAbelianSheaf X) {V W : U.Etale} (a : V ⟶ W) :
    ((restr j).obj A).obj.map a.op = A.obj.map ((etaleMap j).map a).op := rfl

section Setting2

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

end Setting2

section Geom

variable {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U U' : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (j' : U' ⟶ U) [IsOpenImmersion j']

end Geom

section LambdaForget

section PhiLambda

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

end PhiLambda

section PhiLambdaCoh

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

end PhiLambdaCoh

end LambdaForget

section PhiLambdaGen

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

variable (iU' : Ub' ⟶ Xb)
  [IsOpenImmersion iU']

end PhiLambdaGen

section OpenSide

variable {κ : Type}
  [Field κ]
  [Finite κ]
  (p : ℕ)
  [Fact p.Prime]
  [CharP κ p]
  {X U U' : Scheme.{0}}
  (c : X ⟶ Spec (.of κ))
  (jX : U ⟶ X)
  [IsOpenImmersion jX]
  (j' : U' ⟶ U)
  [IsOpenImmersion j']

end OpenSide

end WeilConjectures.CurveTrace.PullbackCoh
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Glue (conj_eq_of_unit pullbackComp_conj_inv)
open Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "𝒜" => smallEtalePullbackPushforwardAdjunction

private theorem r2p_unit {A B : Scheme.{0}} (f : A ⟶ B) [Etale f] (c : SmallEtaleAbelianSheaf B) (V : B.Etale) :
    ((restrAdj f).unit.app c).hom.app (op V) = c.obj.map ((etaleMapAdj f).counit.app V).op := by
  simp [restrAdj]

private theorem r2p_conj_restrCompIso {W U P : Scheme.{0}} (ι : W ⟶ U) [IsOpenImmersion ι] (j : U ⟶ P)
    [IsOpenImmersion j] :
    conjugateEquiv ((restrAdj j).comp (restrAdj ι)) (restrAdj (ι ≫ j)) (restrCompIso ι j).hom =
      (smallEtalePushforwardComp ι j).hom := by
  apply conj_eq_of_unit
  intro c
  apply Sheaf.hom_ext
  ext ⟨V⟩ : 2
  simp only [Adjunction.comp_unit_app, sheafHom_comp_app]
  simp only [r2p_unit, smallEtalePushforward_map_app,
    WeilConjectures.CurveTrace.PullbackCoh.restrCompIso_hom_app_app, smallEtalePushforwardComp_hom_app_app,
    WeilConjectures.CurveTrace.PullbackCoh.restr_obj_map, Functor.comp_obj]
  rw [show ∀ {A B : (SmallEtaleSite W)} (a : A ⟶ B), ((restr ι).obj ((restr j).obj c)).obj.map a.op =
      c.obj.map ((etaleMap j).map ((etaleMap ι).map a)).op from fun _ => rfl]
  simp only [← Functor.map_comp, ← op_comp]
  refine Functor.congr_map c.obj (congrArg Quiver.Hom.op ?_)
  apply MorphismProperty.Over.Hom.ext
  erw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
  simp [etaleMapAdj, etaleMapCompIso, etaleMap]
  exact Category.id_comp _

private theorem r2p_conj_rIP {A B : Scheme.{0}} (f : A ⟶ B) [Etale f] :
    conjugateEquiv (𝒜 f) (restrAdj f) (restrIsoPullback f).hom = 𝟙 _ := by
  apply conj_eq_of_unit
  intro c
  rw [restrIsoPullback, Adjunction.unit_leftAdjointUniq_hom_app, NatTrans.id_app]
  exact (Category.comp_id _).symm

private theorem r2p_conj_right {W U P : Scheme.{0}} (ι : W ⟶ U) [IsOpenImmersion ι] (j : U ⟶ P)
    [IsOpenImmersion j] :
    conjugateEquiv ((𝒜 j).comp (restrAdj ι)) ((restrAdj j).comp (restrAdj ι))
      (Functor.whiskerRight (restrIsoPullback j).hom (restr ι)) = 𝟙 _ := by
  apply conj_eq_of_unit
  intro c
  have hn := (restrAdj ι).unit.naturality ((restrIsoPullback j).hom.app c)
  have hu := Adjunction.unit_leftAdjointUniq_hom_app (restrAdj j) (𝒜 j) c
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Functor.whiskerRight_app, NatTrans.id_app,
    Category.comp_id, Category.assoc, Functor.id_map, Functor.comp_obj] at hn ⊢
  rw [← Functor.map_comp, ← hn, Functor.map_comp, ← Category.assoc, ← restrIsoPullback] at *
  rw [hu]

private theorem r2p_conj_left {W U P : Scheme.{0}} (ι : W ⟶ U) [IsOpenImmersion ι] (j : U ⟶ P)
    [IsOpenImmersion j] :
    conjugateEquiv ((𝒜 j).comp (𝒜 ι)) ((𝒜 j).comp (restrAdj ι))
      (Functor.whiskerLeft (smallEtalePullback j) (restrIsoPullback ι).hom) = 𝟙 _ := by
  apply conj_eq_of_unit
  intro c
  have hu := Adjunction.unit_leftAdjointUniq_hom_app (restrAdj ι) (𝒜 ι) ((smallEtalePullback j).obj c)
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Functor.whiskerLeft_app, NatTrans.id_app,
    Category.assoc, ← Functor.map_comp]
  rw [← restrIsoPullback] at hu
  rw [hu]
  exact (Category.comp_id _).symm

/-- The identification of restriction with pullback is compatible with composition of open immersions -/
theorem _root_.solution {W U P : Scheme.{0}} (ι : W ⟶ U) [IsOpenImmersion ι] (j : U ⟶ P)
    [IsOpenImmersion j] :
    (restrIsoPullback (ι ≫ j)).hom =
      (restrCompIso ι j).hom ≫ Functor.whiskerRight (restrIsoPullback j).hom (restr ι) ≫
        Functor.whiskerLeft (smallEtalePullback j) (restrIsoPullback ι).hom ≫ (smallEtalePullbackComp ι j).inv := by
  apply (conjugateEquiv (𝒜 (ι ≫ j)) (restrAdj (ι ≫ j))).injective
  rw [← conjugateEquiv_comp (𝒜 (ι ≫ j)) ((restrAdj j).comp (restrAdj ι)) (restrAdj (ι ≫ j)),
    ← conjugateEquiv_comp (𝒜 (ι ≫ j)) ((𝒜 j).comp (restrAdj ι)) ((restrAdj j).comp (restrAdj ι)),
    ← conjugateEquiv_comp (𝒜 (ι ≫ j)) ((𝒜 j).comp (𝒜 ι)) ((𝒜 j).comp (restrAdj ι)),
    r2p_conj_rIP, pullbackComp_conj_inv, r2p_conj_left, r2p_conj_right, r2p_conj_restrCompIso]
  simp

end WeilConjectures.Etale
end

end
