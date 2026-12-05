-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartCurveTrace_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:44:02.754703+00:00
-- url     : https://prove2.me/submissions/33a7d8a9-ba47-4a8a-9a80-f5d25edda1df

import Mathlib
import Definitions.hex_6b.hex_74.Def_WeilConjectures_TraceFormula_AdditivityCompactDerived
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_6c.hex_fe.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy1
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans
import Theorems.hex_6a.hex_e1.Thm_WeilConjectures_PoincareDuality_TraceFK_chartH2mu_transfer_degree
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartCurveTrace_transfer`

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
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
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

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartTransferH_coeff {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    (T : FiniteTrace f) {A : Ab.{1}} {G : SmallEtaleAbelianSheaf Y} {F : SmallEtaleAbelianSheaf X}
    (a : const Y A ⟶ G) (b : const X A ⟶ F)
    (e : (smallEtalePullback f).obj G ≅ F)
    (he : (smallEtalePullback f).map a ≫ e.hom = (constIso f A).hom ≫ b)
    (m : ℕ) (z : (const X A).H m) :
    Sheaf.H.map a m (transferH f T A m z) =
      Sheaf.H.map (T.hom.app G) m
        (Sheaf.H.map ((smallEtalePushforward f).map e.inv) m
          ((HFiniteEquiv f F m).symm (Sheaf.H.map b m z))) := by
  let Q := smallEtalePullback f
  let P := smallEtalePushforward f
  let k := constIso f A
  have hh : k.inv ≫ Q.map a = b ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    calc
      _ = k.inv ≫ (Q.map a ≫ e.hom) := Category.assoc _ _ _
      _ = k.inv ≫ k.hom ≫ b := congrArg (k.inv ≫ ·) he
      _ = b := k.inv_hom_id_assoc _
      _ = _ := ((Category.assoc _ _ _).trans
        ((congrArg (b ≫ ·) e.inv_hom_id).trans (Category.comp_id _))).symm
  let w := Sheaf.H.map k.inv m z
  let v := (HFiniteEquiv f (Q.obj (const Y A)) m).symm w
  change Sheaf.H.map a m (Sheaf.H.map (T.hom.app (const Y A)) m v) = _
  have hT : T.hom.app (const Y A) ≫ a = P.map (Q.map a) ≫ T.hom.app G :=
    (T.hom.naturality a).symm
  rw [← Sheaf.H.map_comp_apply, hT, Sheaf.H.map_comp_apply]
  congr 1
  have hleft : Sheaf.H.map (P.map (Q.map a)) m v =
      (HFiniteEquiv f (Q.obj G) m).symm (Sheaf.H.map (Q.map a) m w) :=
    (chartHFinite_symm_map f (Q.map a) m w).symm
  have hright :
      Sheaf.H.map (P.map e.inv) m ((HFiniteEquiv f F m).symm (Sheaf.H.map b m z)) =
      (HFiniteEquiv f (Q.obj G) m).symm (Sheaf.H.map e.inv m (Sheaf.H.map b m z)) :=
    (chartHFinite_symm_map f e.inv m (Sheaf.H.map b m z)).symm
  refine hleft.trans (Eq.trans ?_ hright.symm)
  exact congrArg ((HFiniteEquiv f (Q.obj G) m).symm)
    ((Sheaf.H.map_comp_apply (n := m) k.inv (Q.map a) z).symm.trans
      ((congrArg (fun t ↦ Sheaf.H.map t m z) hh).trans (Sheaf.H.map_comp_apply (n := m) b e.inv z)))

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] [IsDominant f]
  [IsLocallyNoetherian Y]
  (cX : X ⟶ Spec (.of k)) [IsProper cX] [SmoothOfRelativeDimension 1 cX]
  (cY : Y ⟶ Spec (.of k)) [IsProper cY] [SmoothOfRelativeDimension 1 cY] (hf : f ≫ cY = cX)

set_option backward.isDefEq.respectTransparency.types false in
include hf in

/-- The trace of curves is compatible with transfer -/
theorem _root_.solution (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) (z : (constZN X n).H 2) :
    HigherDirectImage.Curve.H2muEquivZMod cY n hn
      (Sheaf.H.map (phi cY n hζ) 2 (transferH f (finiteFlatTrace f) (ZN n) 2 z)) =
      HigherDirectImage.Curve.H2muEquivZMod cX n hn (Sheaf.H.map (phi cX n hζ) 2 z) := by
  let a := phi cY n hζ
  let b := phi cX n hζ
  let m := flat f (betaMu f n)
  have hm : IsIso m := chartMuFlat_isIso f cY n hζ
  let e := @asIso _ _ _ _ m hm
  have hY : f ≫ cY = cX ≫ Spec.map (CommRingCat.ofHom (RingHom.id k)) :=
    hf.trans (by rw [show CommRingCat.ofHom (RingHom.id k) = 𝟙 _ from rfl,
      Spec.map_id, Category.comp_id])
  have hcomp := flat_naturality f a b (betaConst f (ZN n)) (betaMu f n)
    (phi_betaMu f cY cX (RingHom.id k) hY n hζ hζ)
  have hconst : flat f (betaConst f (ZN n)) = (constIso f (ZN n)).hom :=
    (adjG f).homEquiv _ _ |>.symm_apply_apply _
  have he : (smallEtalePullback f).map a ≫ e.hom = (constIso f (ZN n)).hom ≫ b :=
    hcomp.trans (congrArg (· ≫ b) hconst)
  have h := chartTransferH_coeff f (finiteFlatTrace f) a b e he 2 z
  exact (congrArg (HigherDirectImage.Curve.H2muEquivZMod cY n hn) h).trans
    (chartH2mu_transfer_degree f cX cY hf n hn hζ (Sheaf.H.map b 2 z))

end WeilConjectures.PoincareDuality.TraceFK
end

end
