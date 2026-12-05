-- Prove2me | solution 1 for WeilConjectures.Etale.lerayIndependentHigher_zero_qfTraceConst
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T21:24:58.923363+00:00
-- url     : https://prove2.me/submissions/b93b2c6b-7386-457b-b825-90d926cbe808

import Mathlib
import Theorems.hex_fe.hex_84.Thm_WeilConjectures_Etale_exists_common_finite_chart_model
import Theorems.hex_a9.hex_13.Thm_WeilConjectures_Etale_lerayIndependentHigher_self
import Theorems.hex_ea.hex_05.Thm_WeilConjectures_Etale_lerayIndependentHigher_trans
import Theorems.hex_de.hex_8c.Thm_WeilConjectures_Etale_lerayIndependentHigher_zero_qfTraceConst_dominated
import Theorems.hex_5c.hex_6c.Thm_WeilConjectures_Etale_locallyProjective_of_finite_over_spec

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayIndependentHigher_zero_qfTraceConst`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma rat_combine {𝒞 : Type*} [Category* 𝒞] {X₁ X₂ X₃ Z : 𝒞} (I₁ : X₁ ≅ X₂) (I₂ : X₂ ≅ X₃)
    (I : X₁ ≅ X₃) (J : X₂ ≅ X₁) (I₀ : X₁ ≅ X₁) (s₁ : X₁ ⟶ Z) (s₂ : X₂ ⟶ Z) (s₃ : X₃ ⟶ Z)
    (h₁ : I₁ ≪≫ I₂ = I) (h₂ : I₁ ≪≫ J = I₀) (h₀ : I₀ = Iso.refl _)
    (d₁ : J.hom ≫ s₁ = s₂) (d₂ : I₂.hom ≫ s₃ = s₂) : I.hom ≫ s₃ = s₁ := by
  subst h₁ h₀
  have e : I₁.hom ≫ J.hom = 𝟙 _ := by
    have := congrArg Iso.hom h₂
    simpa using this
  rw [Iso.trans_hom, Category.assoc, d₂, ← d₁, reassoc_of% e]

set_option backward.isDefEq.respectTransparency.types false in

/-- The degree-zero trace does not depend on the finite model -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [PerfectField K]
    {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {X : Scheme.{0}}
    (w : Spec (.of B) ⟶ Spec (.of K)) (u : X ⟶ Spec (.of B)) [Flat u] [LocallyOfFinitePresentation u]
    [TopologicalSpace.NoetherianSpace X]
    (a a' : Model u) [IsFinite a.p] [IsFinite a'.p]
    [LocallyOfFiniteType (a.p ≫ w)] [LocallyOfFiniteType (a'.p ≫ w)]
    (ha : LocallyProjective K a.p) (ha' : LocallyProjective K a'.p) (hf : a.j ≫ a.p = a'.j ≫ a'.p) :
    (lerayIndependentHigher w a.j a.p a'.j a'.p ha ha' hf (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (2 * 0)).hom ≫
        (Functor.associator (CurveTr.Lseq ℓ) (Const X) (higher a' 0)).hom ≫
        Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a') =
      (Functor.associator (CurveTr.Lseq ℓ) (Const X) (higher a 0)).hom ≫
        Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a) := by
  obtain ⟨T, i, ra, rb, hi, hfa, hfb, hab, hproj, Ha, Hb⟩ :=
    exists_common_finite_chart_model (K := K) (B := B) a.j a'.j a.p a'.p hf
  haveI := hi
  haveI := hfa
  haveI := hfb
  have hfac : i ≫ ra ≫ a.p = u := by
    rw [← Category.assoc, Ha.w, Category.id_comp, a.fac]
  haveI : IsFinite (ra ≫ a.p) := inferInstance
  haveI : LocallyOfFiniteType ((ra ≫ a.p) ≫ w) := by
    rw [Category.assoc]
    infer_instance
  have hra : LocallyProjective K ra := locallyProjective_of_finite_over_spec K B ra a.p
  have hrb : LocallyProjective K rb := locallyProjective_of_finite_over_spec K B rb a'.p
  have h₁ : a.j ≫ a.p = i ≫ ra ≫ a.p := a.fac.trans hfac.symm
  have h₂ : i ≫ ra ≫ a.p = a'.j ≫ a'.p := hfac.trans a'.fac.symm
  have d₁ := lerayIndependentHigher_zero_qfTraceConst_dominated ℓ w u a ha i (ra ≫ a.p) hproj ra hra rfl Ha
    h₁.symm hfac (qfTraceConst ({ P := T, j := i, p := ra ≫ a.p, fac := hfac } : Model u)) rfl
  have d₂ := lerayIndependentHigher_zero_qfTraceConst_dominated ℓ w u a' ha' i (ra ≫ a.p) hproj rb hrb hab.symm Hb
    h₂ hfac (qfTraceConst ({ P := T, j := i, p := ra ≫ a.p, fac := hfac } : Model u)) rfl
  have c₁ := lerayIndependentHigher_trans w a.j a.p i (ra ≫ a.p) a'.j a'.p ha hproj ha' h₁ h₂ (CurveTr.Dsh ℓ X)
    (constantLevelComplex_isLevel ℓ X) (2 * 0)
  have c₂ := lerayIndependentHigher_trans w a.j a.p i (ra ≫ a.p) a.j a.p ha hproj ha h₁ h₁.symm (CurveTr.Dsh ℓ X)
    (constantLevelComplex_isLevel ℓ X) (2 * 0)
  have c₀ := lerayIndependentHigher_self w a.j a.p ha (h₁.trans h₁.symm) (CurveTr.Dsh ℓ X)
    (constantLevelComplex_isLevel ℓ X) (2 * 0)
  exact rat_combine _ _ _ _ _ _ _ _ c₁ c₂ c₀ d₁ d₂

end WeilConjectures.Etale
end

end
