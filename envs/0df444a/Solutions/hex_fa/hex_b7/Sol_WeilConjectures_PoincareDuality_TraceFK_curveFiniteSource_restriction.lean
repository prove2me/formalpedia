-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.curveFiniteSource_restriction
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:46:32.475359+00:00
-- url     : https://prove2.me/submissions/3bf10a1c-5173-4029-8736-ca28a02f5138

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_6b.hex_74.Def_WeilConjectures_TraceFormula_AdditivityCompactDerived
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans
import Theorems.hex_c9.hex_9e.Thm_WeilConjectures_PoincareDuality_TraceFK_HFinite_restriction_square
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.curveFiniteSource_restriction`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FinPush

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Gen

universe w w' u u' v v'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (F F' : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

theorem mapExactFunctor_id [EnoughInjectives C] {X Y : C} {n : ℕ} (x : Ext X Y n) :
    x.mapExactFunctor (𝟭 C) = x := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    rw [Ext.mapExactFunctor_mk₀]
    rfl
  | succ n ih =>
    obtain ⟨x', rfl⟩ := ExtMap.exists_comp_extClass x
    rw [Ext.mapExactFunctor_comp, ih x', Ext.mapExactFunctor_extClass]
    rfl

end Gen

section HFin

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

lemma HFinite_comp {A B : SmallEtaleAbelianSheaf Y} {r s n : ℕ}
    (w : SmallEtaleCohomology X ((smallEtalePushforward f).obj A) r) (v : Ext A B s)
    (h : r + s = n) :
    HFinite f B n (w.comp (v.mapExactFunctor (smallEtalePushforward f)) h) =
      (HFinite f A r w).comp v h := by
  simp only [HFinite, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.mk'_apply,
    extAdj_apply]
  rw [Ext.mapExactFunctor_comp, ← ExtMap.mapExactFunctor_comp_functor,
    Ext.comp_assoc_of_third_deg_zero,
    mapExactFunctor_natTrans _ _ (smallEtalePullbackPushforwardAdjunction f).counit v,
    mapExactFunctor_id, ← Ext.comp_assoc_of_second_deg_zero]
  exact (Ext.comp_assoc _ _ v (zero_add r) h (by omega)).symm

end HFin

end WeilConjectures.PoincareDuality.FinPush
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.FinPush

namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

set_option backward.isDefEq.respectTransparency.types false in

theorem chartHFinite_symm_map {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    {F G : SmallEtaleAbelianSheaf X} (a : F ⟶ G) (m : ℕ) (z : F.H m) :
    (HFiniteEquiv f G m).symm (Sheaf.H.map a m z) =
      Sheaf.H.map ((smallEtalePushforward f).map a) m ((HFiniteEquiv f F m).symm z) := by
  let P := smallEtalePushforward f
  let w := (HFiniteEquiv f F m).symm z
  apply (HFiniteEquiv f G m).injective
  rw [AddEquiv.apply_symm_apply]
  change z.comp (Ext.mk₀ a) (add_zero m) = HFinite f G m
    (w.comp (Ext.mk₀ (P.map a)) (add_zero m))
  rw [← Ext.mapExactFunctor_mk₀]
  exact ((HFinite_comp f w (Ext.mk₀ a) (add_zero m)).trans
    (congrArg (fun b ↦ b.comp (Ext.mk₀ a) (add_zero m))
      (AddEquiv.apply_symm_apply (HFiniteEquiv f F m) z))).symm

variable {k : Type}
  [Field k]
  [IsAlgClosed k]
  {X Y : Scheme.{0}}
  [IsIntegral X]
  [IsIntegral Y]
  (f : X ⟶ Y)
  [IsFinite f]
  [Flat f]
  [LocallyOfFinitePresentation f]
  [IsDominant f]
  [IsLocallyNoetherian Y]
  (cX : X ⟶ Spec (.of k))
  [IsProper cX]
  [SmoothOfRelativeDimension 1 cX]
  (cY : Y ⟶ Spec (.of k))
  [IsProper cY]
  [SmoothOfRelativeDimension 1 cY]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
namespace WeilConjectures.PoincareDuality.TraceFK

/-- Restriction of the source class of the finite trace along a cartesian square -/
theorem _root_.solution
    {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
    [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
    {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
    (B : Ab.{1}) (z : ((shriek j).obj (const U B)).H 2) :
    let C := (shriek j).obj (const U B)
    let C' := (shriek j').obj (const U' B)
    let e : (smallEtalePullback i).obj C ⟶ C' :=
      (shriekCartesianIso j i u j' hJ).hom.app (const U B) ≫
        (shriek j').map (constIso u B).hom
    Sheaf.H.map ((smallEtalePushforward p').map e) 2
      (pullbackCoeff v
        ((smallEtalePullbackPushforwardAdjunction v).homEquiv _ _ ((bcMap hP).app C))
        2 ((HFiniteEquiv p C 2).symm z)) =
      (HFiniteEquiv p' C' 2).symm
        (Sheaf.H.map e 2
          (pullbackCoeff i ((smallEtalePullbackPushforwardAdjunction i).unit.app C) 2 z)) := by
  intro C C' e
  let y := (HFiniteEquiv p C 2).symm z
  let z₀ := pullbackCoeff i
    ((smallEtalePullbackPushforwardAdjunction i).unit.app C) 2 z
  have hr := HFinite_restriction_square hP C 2 y
  have hz : HFiniteEquiv p C 2 y = z := AddEquiv.apply_symm_apply _ z
  rw [hz] at hr
  have hb :
      pullbackCoeff v
        ((smallEtalePullbackPushforwardAdjunction v).homEquiv _ _ ((bcMap hP).app C))
        2 y = (HFiniteEquiv p' ((smallEtalePullback i).obj C) 2).symm z₀ := by
    apply (HFiniteEquiv p' ((smallEtalePullback i).obj C) 2).injective
    rw [AddEquiv.apply_symm_apply]
    exact hr.symm
  rw [hb]
  exact (chartHFinite_symm_map p' e 2 z₀).symm

end WeilConjectures.PoincareDuality.TraceFK
end

end
