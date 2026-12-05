-- Prove2me | solution 1 for WeilConjectures.Etale.qfTraceConstLevels_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:43:43.739152+00:00
-- url     : https://prove2.me/submissions/2e909be3-2619-4dde-ae5a-df6361e8e8d3

import Mathlib
import Theorems.hex_b5.hex_31.Thm_WeilConjectures_PoincareDuality_TraceFK_qfTraceConst_openFiniteModel_baseChange
import Theorems.hex_a2.hex_e4.Thm_WeilConjectures_Etale_higherShriekBaseChangeLevels_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.qfTraceConstLevels_baseChange`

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
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale.A42q

private theorem theta_app {𝒩 𝒜 𝒳 𝒴 : Type*} [Category* 𝒩] [Category* 𝒜] [Category* 𝒳] [Category* 𝒴]
    (Ls : 𝒩 ⥤ 𝒜) (K : 𝒜 ⥤ 𝒳) (R : 𝒳 ⥤ 𝒴) (K' : 𝒜 ⥤ 𝒴) (τ : K ⋙ R ⟶ K') (ν : 𝒩) :
    ((Functor.associator Ls K R).hom ≫ Functor.whiskerLeft Ls τ).app ν = τ.app (Ls.obj ν) := by
  simp

private theorem app_Dsh {D : Type*} [Category* D] (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{0}}
    {F G : SmallEtaleAbelianSheaf X ⥤ D} (α : F ⟶ G) (ν : ℕ) :
    α.app ((CurveTr.Dsh ℓ X).obj ν) = α.app (const X ((CurveTr.Lseq ℓ).obj ν)) := rfl

set_option backward.isDefEq.respectTransparency.types false in

private theorem qfTraceConst_eq_openFinite {U Y : Scheme.{0}} {u : U ⟶ Y} [Flat u]
    [LocallyOfFinitePresentation u] (a : Model u) [IsFinite a.p]
    [Flat (a.j ≫ a.p)] [LocallyOfFinitePresentation (a.j ≫ a.p)] :
    qfTraceConst a = qfTraceConst (openFiniteModel a.j a.p) := by
  obtain ⟨P, j, p, fac⟩ := a
  subst fac
  rfl

end WeilConjectures.Etale.A42q

namespace WeilConjectures.Etale

open A42q

set_option backward.isDefEq.respectTransparency.types false in

/-- (Var 2) for the degree-zero trace on the levels $\Lambda_\nu$ -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {U Y U' Y' : Scheme.{0}}
    {u : U ⟶ Y} {u' : U' ⟶ Y'} [Flat u] [LocallyOfFinitePresentation u]
    [Flat u'] [LocallyOfFinitePresentation u']
    (a : Model u) [IsFinite a.p] (a' : Model u') [IsFinite a'.p]
    {vX : U' ⟶ U} {vP : a'.P ⟶ a.P} {vY : Y' ⟶ Y}
    (hJ : IsPullback vX a'.j a.j vP) (hP : IsPullback vP a'.p a.p vY) (ν : ℕ) :
    (smallEtalePullback vY).map
        (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a) :
          CurveTr.Dsh ℓ U ⋙ higher a 0 ⟶ CurveTr.Dsh ℓ Y).app ν) ≫
        (constIso vY ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ a.j a.p a'.j a'.p hJ hP 0).app ν ≫
        ((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a') :
          CurveTr.Dsh ℓ U' ⋙ higher a' 0 ⟶ CurveTr.Dsh ℓ Y').app ν := by
  have : Flat (a.j ≫ a.p) := a.fac.symm ▸ inferInstanceAs (Flat u)
  have : LocallyOfFinitePresentation (a.j ≫ a.p) :=
    a.fac.symm ▸ inferInstanceAs (LocallyOfFinitePresentation u)
  have : Flat (a'.j ≫ a'.p) := a'.fac.symm ▸ inferInstanceAs (Flat u')
  have : LocallyOfFinitePresentation (a'.j ≫ a'.p) :=
    a'.fac.symm ▸ inferInstanceAs (LocallyOfFinitePresentation u')
  have h := qfTraceConst_openFiniteModel_baseChange a.j a.p a'.j a'.p hJ hP ((CurveTr.Lseq ℓ).obj ν)
  rw [← qfTraceConst_eq_openFinite a, ← qfTraceConst_eq_openFinite a',
    CategoryTheory.Functor.map_comp, Category.assoc] at h
  rw [theta_app (CurveTr.Lseq ℓ) (Const U) (higher a 0) (Const Y) (qfTraceConst a) ν,
    theta_app (CurveTr.Lseq ℓ) (Const U') (higher a' 0) (Const Y') (qfTraceConst a') ν,
    higherShriekBaseChangeLevels_app, app_Dsh ℓ (higherShriekBaseChange a.j a.p a'.j a'.p hJ hP 0) ν,
    higherShriekBaseChange_app]
  simp only [Functor.comp_map, Category.assoc]
  exact h

end WeilConjectures.Etale
end

end
