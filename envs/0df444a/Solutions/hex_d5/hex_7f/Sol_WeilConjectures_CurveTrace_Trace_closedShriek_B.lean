-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.closedShriek_B
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T05:50:15.832159+00:00
-- url     : https://prove2.me/submissions/b5d9b7d9-929c-4111-ae92-75823da88fb1

import Mathlib
import Definitions.hex_79.hex_9f.Def_WeilConjectures_CurveTrace_TraceClosed
import Theorems.hex_84.hex_d5.Thm_WeilConjectures_CurveTrace_Trace_closedShriek_cube

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Trace.closedShriek_B`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Twist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

section Transport
variable {W X Y : Scheme.{0}}

@[reassoc]
theorem pull_map_eqToHom {u v : W ⟶ X} (e : u = v) {B B' : SmallEtaleAbelianSheaf X} (x : B ⟶ B') :
    (smallEtalePullback u).map x ≫ eqToHom (congrArg (fun d => (smallEtalePullback d).obj B') e) =
      eqToHom (congrArg (fun d => (smallEtalePullback d).obj B) e) ≫ (smallEtalePullback v).map x := by
  subst e
  simp

end Transport

variable {X Y X' Y' : Scheme.{0}}
  {f' : Y' ⟶ X'}
  (σ : X' ⟶ X')
  (F : Y' ⟶ Y')
  (H' : IsPullback F f' f' σ)

end WeilConjectures.CurveTrace.Twist
end

end

section

set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section BaseChange

variable (n : ℕ)
  {Y Y' : Scheme.{0}}
  (g : Y' ⟶ Y)
  [IsFinite g]
  (σ : Y ⟶ Y)
  [IsIso σ]
  (σ' : Y' ⟶ Y')
  [IsIso σ']

end BaseChange

section ClosedR1Ab

variable {Xb Ub Zb Zh : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)

variable (σ : Xb ⟶ Xb) (σZ : Zb ⟶ Zb) (F : Ub ⟶ Ub) (FZ : Zh ⟶ Zh)
  (Hι : IsPullback F ι ι σ) (HιZ : IsPullback FZ ιZ ιZ σZ) (Hib : IsPullback σZ ib ib σ)
  (H' : IsPullback FZ ip ip F)

set_option maxHeartbeats 400000 in

/-- The adjoint closed comparison commutes with base change along self-maps -/
theorem _root_.solution (M : SmallEtaleAbelianSheaf Zh) :
    (smallEtalePullback σ).map (closedShriekPsi ι ib ip ιZ S1 M) ≫ (bcMap Hib).app ((shriek ιZ).obj M) ≫
        (smallEtalePushforward ib).map
          ((ParallelComponents.Pasting.shriekCartesianIso ιZ σZ FZ ιZ HιZ).hom.app M) =
      (ParallelComponents.Pasting.shriekCartesianIso ι σ F ι Hι).hom.app
          ((smallEtalePushforward ip).obj M) ≫
        (shriek ι).map ((bcMap H').app M) ≫
        closedShriekPsi ι ib ip ιZ S1 ((smallEtalePullback FZ).obj M) := by
  have bcI : (smallEtalePullback ib).map ((bcMap Hib).app ((shriek ιZ).obj M)) ≫
      ((smallEtalePullbackPushforwardAdjunction ib).counit.app
        ((smallEtalePullback σZ).obj ((shriek ιZ).obj M)) :
        (smallEtalePullback ib).obj ((smallEtalePushforward ib).obj
          ((smallEtalePullback σZ).obj ((shriek ιZ).obj M))) ⟶
          (smallEtalePullback σZ).obj ((shriek ιZ).obj M)) =
      (smallEtalePullbackComp ib σ).inv.app _ ≫
        eqToHom (congrArg (fun d => (smallEtalePullback d).obj
          ((smallEtalePushforward ib).obj ((shriek ιZ).obj M))) Hib.w.symm) ≫
        (smallEtalePullbackComp σZ ib).hom.app _ ≫
        (smallEtalePullback σZ).map ((smallEtalePullbackPushforwardAdjunction ib).counit.app
          ((shriek ιZ).obj M) :
          (smallEtalePullback ib).obj ((smallEtalePushforward ib).obj ((shriek ιZ).obj M)) ⟶
            (shriek ιZ).obj M) := by
    rw [HigherDirectImage.Res.bc_counit Hib, Iso.inv_hom_id_app_assoc]
  have bcH : (smallEtalePullback ip).map ((bcMap H').app M) ≫
      ((smallEtalePullbackPushforwardAdjunction ip).counit.app ((smallEtalePullback FZ).obj M) :
        (smallEtalePullback ip).obj ((smallEtalePushforward ip).obj
          ((smallEtalePullback FZ).obj M)) ⟶ (smallEtalePullback FZ).obj M) =
      (smallEtalePullbackComp ip F).inv.app _ ≫
        eqToHom (congrArg (fun d => (smallEtalePullback d).obj
          ((smallEtalePushforward ip).obj M)) H'.w.symm) ≫
        (smallEtalePullbackComp FZ ip).hom.app _ ≫
        (smallEtalePullback FZ).map ((smallEtalePullbackPushforwardAdjunction ip).counit.app M :
          (smallEtalePullback ip).obj ((smallEtalePushforward ip).obj M) ⟶ M) := by
    rw [HigherDirectImage.Res.bc_counit H', Iso.inv_hom_id_app_assoc]
  have bcH2 := congrArg (fun x => (shriek ιZ).map x) bcH
  simp only [CategoryTheory.Functor.map_comp] at bcH2
  have n1 := (smallEtalePullbackComp ib σ).inv.naturality (closedShriekPsi ι ib ip ιZ S1 M)
  have n3 := (smallEtalePullbackComp σZ ib).hom.naturality (closedShriekPsi ι ib ip ιZ S1 M)
  have n4 := (ParallelComponents.Pasting.shriekCartesianIso ιZ σZ FZ ιZ HιZ).hom.naturality
    ((smallEtalePullbackPushforwardAdjunction ip).counit.app M :
      (smallEtalePullback ip).obj ((smallEtalePushforward ip).obj M) ⟶ M)
  have n5 := (ParallelComponents.Pasting.shriekCartesianIso ι ib ip ιZ S1).hom.naturality
    ((bcMap H').app M)
  have tr := closedShriekPsi_transpose ι ib ip ιZ S1 M
  have cube := closedShriek_cube ι ib ip ιZ S1 σ σZ F FZ Hι HιZ Hib H' ((smallEtalePushforward ip).obj M)
  simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at n1 n3 n4 n5
  apply ((smallEtalePullbackPushforwardAdjunction ib).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_comp, Category.assoc,
    Functor.comp_obj]
  rw [Adjunction.counit_naturality, closedShriekPsi_transpose, reassoc_of% bcI, reassoc_of% n1,
    Twist.pull_map_eqToHom_assoc Hib.w.symm, reassoc_of% n3,
    ← CategoryTheory.Functor.map_comp_assoc (smallEtalePullback σZ), tr]
  simp only [closedShriekTau, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [n4, reassoc_of% cube, reassoc_of% n5, bcH2]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]

variable {Z U : Scheme.{0}}
  (iZ : Z ⟶ U)

end ClosedR1Ab

section ClosedR1Lambda

variable (n : ℕ)

variable {Xb Ub Zb Zh Z U : Scheme.{0}}
  (ι : Ub ⟶ Xb)
  [IsOpenImmersion ι]
  (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib]
  (ip : Zh ⟶ Ub)
  [IsClosedImmersion ip]
  (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ]
  (S1 : IsPullback ip ιZ ι ib)
  (iZ : Z ⟶ U)

variable (σ : Xb ⟶ Xb)
  [IsIso σ]
  (σZ : Zb ⟶ Zb)
  [IsIso σZ]
  (F : Ub ⟶ Ub)
  (FZ : Zh ⟶ Zh)
  (Hι : IsPullback F ι ι σ)
  (HιZ : IsPullback FZ ιZ ιZ σZ)
  (H' : IsPullback FZ ip ip F)

end ClosedR1Lambda

section Closed

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U Z : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (iZ : Z ⟶ U) [IsClosedImmersion iZ]

variable [IsProper c] [IsProper (iZ ≫ jX ≫ c)]

variable (P : CochainComplex (Sheaves Z n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
  [CochainComplex.IsStrictlyGE (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P) m]

end Closed

end WeilConjectures.CurveTrace.Trace
end

end
