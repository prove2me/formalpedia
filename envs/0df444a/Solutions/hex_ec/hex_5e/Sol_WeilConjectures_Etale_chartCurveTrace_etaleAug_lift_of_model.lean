-- Prove2me | solution 1 for WeilConjectures.Etale.chartCurveTrace_etaleAug_lift_of_model
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:19:52.397809+00:00
-- url     : https://prove2.me/submissions/5ec690b6-7bab-41f2-8d18-0a326d23cb8d

import Mathlib
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_4b.hex_78.Def_WeilConjectures_PoincareDuality_TraceFKChartCurveCoordinateChangeHeavy
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans
import Theorems.hex_32.hex_3c.Thm_WeilConjectures_Etale_exists_finite_trace_transport

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartCurveTrace_etaleAug_lift_of_model`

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
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
namespace WeilConjectures.PoincareDuality.TraceFK

theorem chartCurveTraceValue_openFiniteConstTrace
    {k : Type} [Field k] [IsAlgClosed k] {U P Y : Scheme.{0}} [IsIntegral Y]
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y) [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (cY : Y ⟶ Spec (.of k)) [IsProper cY] [SmoothOfRelativeDimension 1 cY]
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (z : ((shriek j).obj (constZN U n)).H 2) :
    chartCurveTraceValue j p cY n hn hζ z =
      HigherDirectImage.Curve.H2muEquivZMod cY n hn
        (Sheaf.H.map (phi cY n hζ) 2
          (Sheaf.H.map (openFiniteConstTrace j p (ZN n)) 2
            ((HFiniteEquiv p ((shriek j).obj (const U (ZN n))) 2).symm z))) := by
  let C := (shriek j).obj (const U (ZN n))
  let D := (shriek j).obj ((smallEtalePullback (j ≫ p)).obj (const Y (ZN n)))
  let a : C ⟶ D := (shriek j).map (constIso (j ≫ p) (ZN n)).inv
  let t := (supportedTrace j p).app (const Y (ZN n))
  let deg := fun x : (const Y (ZN n)).H 2 =>
    HigherDirectImage.Curve.H2muEquivZMod cY n hn (Sheaf.H.map (phi cY n hζ) 2 x)
  change deg (Sheaf.H.map t 2 ((HFiniteEquiv p D 2).symm (Sheaf.H.map a 2 z))) =
    deg (Sheaf.H.map ((smallEtalePushforward p).map a ≫ t) 2 ((HFiniteEquiv p C 2).symm z))
  rw [chartHFinite_symm_map p a 2 z, Sheaf.H.map_comp_apply]
  rfl

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality.TraceFK WeilConjectures.ProjLine

namespace WeilConjectures.Etale

/-- The curve trace of a finite model factors through any étale refinement -/
theorem _root_.solution {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {V U W P Q : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ P1 Ω) [IsFinite p] [Etale (j ≫ p)]
    (a : V ⟶ Q) [IsOpenImmersion a] (r : Q ⟶ P1 Ω) [IsFinite r] [Etale (a ≫ r)]
    (b : V ⟶ U) [Etale b] (g : U ⟶ W) [Etale g]
    (h : a ≫ r = (b ≫ g) ≫ (j ≫ p))
    [IsIntegral (P1 Ω)] [IsProper (P1.π Ω)] [SmoothOfRelativeDimension 1 (P1.π Ω)]
    (n : ℕ) [NeZero n] (hn : (n : Ω) ≠ 0) {ζ : Ω} (hζ : IsPrimitiveRoot ζ n)
    (z : ((shriek a).obj (const V (ZN n))).H 2) :
    ∃ y : ((shriek j).obj ((shriek g).obj (const U (ZN n)))).H 2,
      chartCurveTraceValue j p (P1.π Ω) n hn hζ
        (Sheaf.H.map ((shriek j).map (etaleAug g (ZN n))) 2 y) =
      chartCurveTraceValue a r (P1.π Ω) n hn hζ z := by
  let A := ZN.{0} n
  let P₁ := smallEtalePushforward p
  let F := (shriek g).obj (const U A)
  let v := (shriek j).map (etaleAug g A)
  let τ := openFiniteConstTrace j p A
  obtain ⟨T, hT⟩ := exists_finite_trace_transport j p a r b g h A
  let z₀ := (HFiniteEquiv r ((shriek a).obj (const V A)) 2).symm z
  let L := HFiniteEquiv p ((shriek j).obj F) 2
  let y := L (Sheaf.H.map T 2 z₀)
  refine ⟨y, ?_⟩
  have hy : (HFiniteEquiv p ((shriek j).obj (const W A)) 2).symm (Sheaf.H.map v 2 y) =
      Sheaf.H.map (P₁.map v) 2 (Sheaf.H.map T 2 z₀) := by
    rw [chartHFinite_symm_map p v]
    exact congrArg (Sheaf.H.map (P₁.map v) 2) (L.symm_apply_apply _)
  let degree := fun x : (const (P1 Ω) A).H 2 =>
    WeilConjectures.HigherDirectImage.Curve.H2muEquivZMod (P1.π Ω) n hn
      (Sheaf.H.map (phi (P1.π Ω) n hζ) 2 x)
  have h₁ := Sheaf.H.map_comp_apply (n := 2) T (P₁.map v ≫ τ) z₀
  have h₂ := Sheaf.H.map_comp_apply (n := 2) (P₁.map v) τ (Sheaf.H.map T 2 z₀)
  have hcoh :
      Sheaf.H.map τ 2
        ((HFiniteEquiv p ((shriek j).obj (const W A)) 2).symm (Sheaf.H.map v 2 y)) =
      Sheaf.H.map (openFiniteConstTrace a r A) 2 z₀ :=
    (congrArg (Sheaf.H.map τ 2) hy).trans <|
      (h₂.symm.trans h₁.symm).trans (congrArg (fun f => Sheaf.H.map f 2 z₀) hT)
  have hj := chartCurveTraceValue_openFiniteConstTrace j p (P1.π Ω) n hn hζ (Sheaf.H.map v 2 y)
  have ha := chartCurveTraceValue_openFiniteConstTrace a r (P1.π Ω) n hn hζ z
  exact hj.trans ((congrArg degree hcoh).trans ha.symm)

end WeilConjectures.Etale
end

end
