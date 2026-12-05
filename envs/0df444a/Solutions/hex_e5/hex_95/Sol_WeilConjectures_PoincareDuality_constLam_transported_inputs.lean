-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.constLam_transported_inputs
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:10:14.413464+00:00
-- url     : https://prove2.me/submissions/4ce2b66d-e4b1-4b47-9579-fe8a1447c3f3

import Mathlib
import Definitions.hex_82.hex_f3.Def_WeilConjectures_CurveTrace_LccTrivializationHeavy
import Definitions.hex_5c.hex_3d.Def_WeilConjectures_CurveTrace_PerfectOpenConstructibleBoundsHeavy2
import Definitions.hex_ff.hex_49.Def_WeilConjectures_Etale_ConstructibleTorsionStratification
import Definitions.hex_d8.hex_dc.Def_WeilConjectures_Etale_FiniteEtaleSplittingHeavy2
import Definitions.hex_d4.hex_f7.Def_WeilConjectures_TraceFormula_FinitenessTraceHeavy3
import Theorems.hex_7c.hex_49.Thm_WeilConjectures_CurveTrace_CurveExtension_exists_finite_compactified_cover
import Theorems.hex_34.hex_a3.Thm_WeilConjectures_CurveTrace_TrivializingCover_nsmul_id_coeff
import Theorems.hex_91.hex_f5.Thm_WeilConjectures_CurveTrace_finite_Hc
import Theorems.hex_15.hex_df.Thm_WeilConjectures_PoincareDuality_CurveDu_degZeroDuality_const
import Theorems.hex_04.hex_20.Thm_WeilConjectures_PoincareDuality_FinPush_bijective_dualMap_step1
import Theorems.hex_fd.hex_71.Thm_WeilConjectures_PoincareDuality_OpenDivisors_openHfin_two_zero
import Theorems.hex_d2.hex_b7.Thm_WeilConjectures_PoincareDuality_TrC2_PsiM_qAb_bijective
import Theorems.hex_3c.hex_af.Thm_WeilConjectures_PoincareDuality_bijective_dualMap_two_of_isIso_jCompl
import Theorems.hex_b3.hex_4d.Thm_WeilConjectures_PoincareDuality_bijective_dualMap_zero_of_goodEpis
import Theorems.hex_c7.hex_62.Thm_WeilConjectures_PoincareDuality_card_compactH1_lam_dual_of_boundary
import Theorems.hex_5d.hex_a0.Thm_WeilConjectures_PoincareDuality_card_compactH1_lam_dual_of_isIso_jCompl
import Theorems.hex_8b.hex_27.Thm_WeilConjectures_PoincareDuality_compactH_zero_of_boundary
import Theorems.hex_ec.hex_dd.Thm_WeilConjectures_PoincareDuality_dualAt_const_of_lam
import Theorems.hex_89.hex_91.Thm_WeilConjectures_PoincareDuality_dualAt_of_iso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.constLam_transported_inputs`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma nsmul_id_kernel_eq_zero {X : Scheme.{0}} {M F : SmallEtaleAbelianSheaf X} (p : M ⟶ F)
    (n : ℕ) (hM : n • 𝟙 M = 0) : n • 𝟙 (kernel p) = 0 := by
  have e : n • kernel.ι p = kernel.ι p ≫ (n • 𝟙 M) := by
    rw [Preadditive.comp_nsmul, Category.comp_id]
  rw [← cancel_mono (kernel.ι p), Preadditive.nsmul_comp, Category.id_comp, zero_comp, e, hM,
    comp_zero]

section Dual

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
  (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
    →+ QlZl ℓ)

lemma degZero_iff (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) :
    DegZeroDuality ℓ i d Tr F ↔ Function.Bijective (dualMap ℓ i d Tr F (2 * d) 0 (add_zero _)) :=
  Iff.rfl

end Dual

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.CurveDu

open WeilConjectures.Etale WeilConjectures.PoincareDuality.ExtQ WeilConjectures.PoincareDuality.CurveTr

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

theorem preconnectedSpace_openCompl : PreconnectedSpace (openCompl i).toScheme := by
  have h : IsPreirreducible ((openCompl i : Cb.Opens) : Set Cb) :=
    (IrreducibleSpace.isIrreducible_univ Cb).isPreirreducible.open_subset (openCompl i).isOpen
      (Set.subset_univ _)
  have : PreconnectedSpace ((openCompl i : Cb.Opens) : Set Cb) :=
    Subtype.preconnectedSpace h.isPreconnected
  exact this

include c in

theorem degZeroDuality_const' (hℓ : (ℓ : K) ≠ 0)
    (Tr : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ)
    [Nonempty (openCompl i).toScheme] (ν : ℕ) :
    DegZeroDuality ℓ i 1 Tr.toAddMonoidHom (const (openCompl i).toScheme (Lam.{0} ℓ ν)) :=
  haveI := preconnectedSpace_openCompl i
  degZeroDuality_const ℓ c i hℓ Tr ν

end WeilConjectures.PoincareDuality.CurveDu
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FinPush

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.PoincareDuality.FinPush.shriek_pfl

section Natural

open TraceFormula.Finiteness

variable {U Z X X'' : Scheme.{0}}
  (j : U ⟶ X)
  [IsOpenImmersion j]
  (i : Z ⟶ X)
  [IsEmpty ↑(pullback j i)]
  (f : X'' ⟶ X)
  [IsFinite f]

end Natural

section Cup

variable (ℓ : ℕ) [Fact ℓ.Prime] {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i]
  (f : X'' ⟶ X) [IsFinite f] [Etale (pullback.fst (jCompl i) f)]
  [IsFinite (pullback.fst (jCompl i) f)]
  (e : shriek (pullback.fst (jCompl i) f) ≅ smallEtalePushforward (pullback.fst (jCompl i) f))

end Cup

section Open

variable (ℓ : ℕ) [Fact ℓ.Prime] {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i]
  (f : X'' ⟶ X)

end Open

section Step1

variable (ℓ : ℕ) [Fact ℓ.Prime] {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i]
  (f : X'' ⟶ X) [IsFinite f] [Etale (pullback.fst (jCompl i) f)]
  [IsFinite (pullback.fst (jCompl i) f)]
  (e : shriek (pullback.fst (jCompl i) f) ≅ smallEtalePushforward (pullback.fst (jCompl i) f))

theorem bijective_dualMap_step1' (d : ℕ)
    (Tr : SmallEtaleCohomology X ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    (F : SmallEtaleAbelianSheaf (pullback (jCompl i) f)) (r s : ℕ) (h : r + s = 2 * d)
    (hF : Function.Bijective (dualMap ℓ (pullback.fst f i) d
      (trStep1 ℓ i f (ShriekFin.shriekIsoPushforward _) (2 * d) Tr) ((Tφ i f).obj F) r s h)) :
    Function.Bijective
      (dualMap ℓ i d Tr ((smallEtalePushforward (pullback.fst (jCompl i) f)).obj F) r s h) :=
  bijective_dualMap_step1 ℓ i f _ d Tr F r s h hF

end Step1

end WeilConjectures.PoincareDuality.FinPush
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.ConstKill

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.ExtQ WeilConjectures.P1Proper.Torsor0A5G

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma lam_nsmul_eq_zero (ν : ℕ) : (ℓ ^ (ν + 1)) • 𝟙 (Lam.{0} ℓ ν) = 0 := by
  ext ⟨a⟩
  simp only [AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id, AddMonoidHom.nsmul_apply,
    AddMonoidHom.id_apply, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]
  apply ULift.ext
  change (ℓ ^ (ν + 1)) • (a : ZMod (ℓ ^ (ν + 1))) = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end WeilConjectures.PoincareDuality.ConstKill
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality

private theorem finiteHom_to_Q_of_killed {A : Type*} [AddCommGroup A] [Finite A]
    (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) (hA : ∀ a : A, ℓ ^ (ν + 1) • a = 0) :
    Finite (A →+ QlZl ℓ) := by
  let e := CurveDu.torsEquiv ℓ ν
  haveI : Finite {q : QlZl ℓ // ℓ ^ (ν + 1) • q = 0} :=
    e.finite_iff.mp inferInstance
  let lift (f : A →+ QlZl ℓ) (a : A) : {q : QlZl ℓ // ℓ ^ (ν + 1) • q = 0} :=
    ⟨f a, by rw [← map_nsmul, hA, map_zero]⟩
  exact Finite.of_injective lift fun f g h => AddMonoidHom.ext fun a =>
    congrArg (fun k => (k a).val) h

theorem compactH_lam_killed {X Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
    (ℓ : ℕ) [Fact ℓ.Prime] (ν q : ℕ)
    (a : SmallEtaleCohomology X ((shriek (jCompl i)).obj
      (const (openCompl i).toScheme (Lam.{0} ℓ ν))) q) :
    ℓ ^ (ν + 1) • a = 0 := by
  let F := const (openCompl i).toScheme (Lam.{0} ℓ ν)
  have hF : ℓ ^ (ν + 1) • 𝟙 F = 0 := by
    rw [← ExtQ.F_map_nsmul, ConstKill.lam_nsmul_eq_zero, Functor.map_zero]
  rw [← H_map_nsmul_id, ← CategoryTheory.Functor.map_id, ← Functor.map_nsmul,
    hF, Functor.map_zero, Sheaf.H.map_apply, Ext.mk₀_zero, Ext.comp_zero]

set_option backward.isDefEq.respectTransparency.types false in
theorem finite_compactH1_lam_dual {K : Type} [Field K] [IsAlgClosed K]
    {X Z : Scheme.{0}} [IsIntegral X] (c : X ⟶ Spec (.of K)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (ν : ℕ) :
    Finite (SmallEtaleCohomology X ((shriek (jCompl i)).obj
      (const (openCompl i).toScheme (Lam.{0} ℓ ν))) 1 →+ QlZl ℓ) := by
  haveI : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hn : ((ℓ ^ (ν + 1) : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hℓ
  let A := Lam.{0} ℓ ν
  let e := hIso (CurveDu.eUA i A) 1
  haveI : Finite (CurveTrace.Hc i (const X A) 1) :=
    CurveTrace.finite_Hc c i (ℓ ^ (ν + 1)) hn 1
  haveI := e.toEquiv.finite_iff.mpr (inferInstance : Finite (CurveTrace.Hc i (const X A) 1))
  exact finiteHom_to_Q_of_killed ℓ ν (compactH_lam_killed i ℓ ν 1)

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.TrC2

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FinPush WeilConjectures.PoincareDuality.ExtQ

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Transport

variable {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i] (f : X'' ⟶ X) [IsFinite f]
  [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

lemma H_epsM_bijective_of (M : Ab.{1}) (n : ℕ) (h : Function.Bijective (PsiM i f M n)) :
    Function.Bijective (Sheaf.H.map ((shriek (jCompl i)).map (epsM i f M)) n) := by
  have e : ⇑(Sheaf.H.map ((shriek (jCompl i)).map (epsM i f M)) n) =
      ⇑(PsiM i f M n) ∘ ⇑(PhiM i f M n) := by
    funext y
    simp [PsiM]
  rw [e]
  exact h.comp (PhiM i f M n).bijective

end Transport

section C2

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

include c in

theorem trStep1_bijective (hℓ : (ℓ : K) ≠ 0)
    (Tr : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ)
    {X'' : Scheme.{0}} [IsIntegral X''] (c'' : X'' ⟶ Spec (.of K)) [IsProper c'']
    [SmoothOfRelativeDimension 1 c''] (f : X'' ⟶ Cb) [IsFinite f] (hfc : f ≫ c = c'')
    [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]
    [Surjective (pullback.fst (jCompl i) f)] :
    Function.Bijective
      (trStep1 ℓ i f (ShriekFin.shriekIsoPushforward _) (2 * 1) Tr.toAddMonoidHom) := by
  have hε : Function.Bijective (Sheaf.H.map ((shriek (jCompl i)).map
      (epsQ ℓ (pullback.fst (jCompl i) f) (ShriekFin.shriekIsoPushforward _))) 2) :=
    H_epsM_bijective_of i f (qAb ℓ) 2 (PsiM_qAb_bijective ℓ c i hℓ Tr c'' f hfc)
  rw [trStep1]
  simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom]
  exact ((Tr.bijective.comp hε).comp ((AddEquiv.bijective _).comp (AddEquiv.bijective _))).comp
    (AddEquiv.bijective _)

end C2

end WeilConjectures.PoincareDuality.TrC2
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Dual

lemma dualAt_of_isZero {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
    (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    {F : SmallEtaleAbelianSheaf (openCompl i).toScheme} (hF : IsZero F) (s : ℕ) :
    ∀ r (h : r + s = 2 * d), Function.Bijective (dualMap ℓ i d Tr F r s h) := by
  have hS : IsZero ((shriek (jCompl i)).obj F) := (shriek (jCompl i)).map_isZero hF
  intro r h
  have h1 : ∀ y : Ext F (qSh ℓ (openCompl i).toScheme) s, y = 0 := fun y => by
    rw [← Ext.mk₀_id_comp y, hF.eq_of_src (𝟙 F) 0, Ext.mk₀_zero, Ext.zero_comp]
  have h2 : ∀ x : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r, x = 0 := fun x => by
    rw [← Ext.comp_mk₀_id x, hS.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.comp_zero]
  refine ⟨fun a b _ => (h1 a).trans (h1 b).symm, fun β => ⟨0, ?_⟩⟩
  ext x
  rw [h2 x, map_zero, map_zero]

end Dual

section Curve

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

include c in

/-- Duality inputs transported along a finite étale cover -/
theorem _root_.solution (hℓ : (ℓ : K) ≠ 0)
    (Tr : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ)
    {X'' : Scheme.{0}} [IsIntegral X''] (c'' : X'' ⟶ Spec (.of K)) [IsProper c'']
    [SmoothOfRelativeDimension 1 c''] (f : X'' ⟶ Cb) [IsFinite f] (hfc : f ≫ c = c'')
    [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]
    (ν : ℕ) :
    (∀ G : SmallEtaleAbelianSheaf (openCompl (pullback.fst f i)).toScheme,
      IsFiniteLocallyConstant G → (∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) →
      ∀ r (h : r + 0 = 2 * 1), Function.Bijective (dualMap ℓ (pullback.fst f i) 1
        (FinPush.trStep1 ℓ i f (ShriekFin.shriekIsoPushforward _) (2 * 1) Tr.toAddMonoidHom)
        G r 0 h)) ∧
    (Finite (SmallEtaleCohomology X'' ((shriek (jCompl (pullback.fst f i))).obj
        (const (openCompl (pullback.fst f i)).toScheme (Lam.{0} ℓ ν))) 1 →+ QlZl ℓ) ∧
      Nat.card (SmallEtaleCohomology X'' ((shriek (jCompl (pullback.fst f i))).obj
        (const (openCompl (pullback.fst f i)).toScheme (Lam.{0} ℓ ν))) 1 →+ QlZl ℓ) ≤
        Nat.card (Ext (const (openCompl (pullback.fst f i)).toScheme (Lam.{0} ℓ ν))
          (qSh ℓ (openCompl (pullback.fst f i)).toScheme) 1)) ∧
    (∀ r (h : r + 2 = 2 * 1), Function.Bijective (dualMap ℓ (pullback.fst f i) 1
        (FinPush.trStep1 ℓ i f (ShriekFin.shriekIsoPushforward _) (2 * 1) Tr.toAddMonoidHom)
        (const (openCompl (pullback.fst f i)).toScheme (Lam.{0} ℓ ν)) r 2 h)) := by
  classical
  haveI : IsFinite (pullback.fst f i ≫ c'') := by
    rw [← hfc, ← Category.assoc, pullback.condition, Category.assoc]
    infer_instance
  have transportBijective (hne : Nonempty (openCompl (pullback.fst f i)).toScheme) :
      Function.Bijective (FinPush.trStep1 ℓ i f (ShriekFin.shriekIsoPushforward _)
        (2 * 1) Tr.toAddMonoidHom) := by
    haveI : Nonempty ↥(pullback (jCompl i) f) :=
      ⟨(FinPush.phiOpen i f).inv (Classical.choice hne)⟩
    haveI : PreconnectedSpace (openCompl i).toScheme := CurveDu.preconnectedSpace_openCompl i
    haveI : Surjective (pullback.fst (jCompl i) f) := by
      let π := pullback.fst (jCompl i) f
      exact ⟨Set.range_eq_univ.mp
        (IsClopen.eq_univ ⟨π.isClosedMap.isClosed_range, π.isOpenMap.isOpen_range⟩
          (Set.range_nonempty _))⟩
    exact TrC2.trStep1_bijective ℓ c i hℓ Tr c'' f hfc
  have nonemptyBoundary (hj : ¬ IsIso (jCompl (pullback.fst f i))) :
      Nonempty ↥(pullback f i) := by
    refine (@not_isEmpty_iff ↥(pullback f i)).mp (fun hz ↦ ?_)
    letI := hz
    apply hj
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨inferInstance, ⟨fun x ↦ ?_⟩⟩
    have hx : x ∈ openCompl (pullback.fst f i) := by
      show x ∉ Set.range (pullback.fst f i)
      rintro ⟨z, -⟩
      exact isEmptyElim z
    exact ⟨⟨x, hx⟩, by simp⟩
  have degreeTwo :
    ∀ r (h : r + 2 = 2 * 1), Function.Bijective (dualMap ℓ (pullback.fst f i) 1
        (FinPush.trStep1 ℓ i f (ShriekFin.shriekIsoPushforward _) (2 * 1) Tr.toAddMonoidHom)
        (const (openCompl (pullback.fst f i)).toScheme (Lam.{0} ℓ ν)) r 2 h) := by
    intro r h
    by_cases he : IsEmpty (openCompl (pullback.fst f i)).toScheme
    · letI := he
      exact dualAt_of_isZero ℓ (pullback.fst f i) 1 _
        (ShriekFin.isZero_of_isEmpty_scheme _) 2 r h
    · by_cases hj : IsIso (jCompl (pullback.fst f i))
      · letI := hj
        obtain rfl : r = 0 := by omega
        let Tr' := AddEquiv.ofBijective _ (transportBijective (not_isEmpty_iff.mp he))
        exact bijective_dualMap_two_of_isIso_jCompl (pullback.fst f i) c'' ℓ hℓ Tr' ν
      ·
        obtain rfl : r = 0 := by omega
        haveI : Nonempty (openCompl (pullback.fst f i)).toScheme := not_isEmpty_iff.mp he
        haveI : Nonempty ↥(pullback f i) := nonemptyBoundary hj
        haveI := compactH_zero_of_boundary (pullback.fst f i) (Lam.{0} ℓ ν)
        haveI := OpenDivisors.openHfin_two_zero c'' (pullback.fst f i) ℓ hℓ ν
        haveI : Subsingleton (Ext (const (openCompl (pullback.fst f i)).toScheme (Lam.{0} ℓ ν))
            (qSh ℓ (openCompl (pullback.fst f i)).toScheme) 2) :=
          (extQEquiv ℓ _ ν 2).toEquiv.subsingleton
        refine ⟨fun x y _ ↦ Subsingleton.elim x y, fun φ ↦ ⟨0, ?_⟩⟩
        apply AddMonoidHom.ext
        intro x
        rw [Subsingleton.elim x 0, map_zero, map_zero]
  have degreeZero :
    ∀ G : SmallEtaleAbelianSheaf (openCompl (pullback.fst f i)).toScheme,
      IsFiniteLocallyConstant G → (∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) →
      ∀ r (h : r + 0 = 2 * 1), Function.Bijective (dualMap ℓ (pullback.fst f i) 1
        (FinPush.trStep1 ℓ i f (ShriekFin.shriekIsoPushforward _) (2 * 1) Tr.toAddMonoidHom)
        G r 0 h) := by
    intro G hG hN r h
    by_cases he : IsEmpty (openCompl (pullback.fst f i)).toScheme
    · letI := he
      exact dualAt_of_isZero ℓ (pullback.fst f i) 1 _
        (ShriekFin.isZero_of_isEmpty_scheme G) 0 r h
    · let U := (openCompl (pullback.fst f i)).toScheme
      haveI : Nonempty U := not_isEmpty_iff.mp he
      let Tr' := AddEquiv.ofBijective _ (transportBijective (inferInstance : Nonempty U))
      let P := fun L : SmallEtaleAbelianSheaf U =>
        IsFiniteLocallyConstant L ∧ ∃ N : ℕ, (ℓ ^ N) • 𝟙 L = 0
      have hvan (L : SmallEtaleAbelianSheaf U) (hL : P L) :
          Subsingleton (SmallEtaleCohomology X'' ((shriek (jCompl (pullback.fst f i))).obj L) 3) := by
        obtain ⟨N, hN⟩ := hL.2
        have hn : ((ℓ ^ N : ℕ) : K) ≠ 0 := by
          rw [Nat.cast_pow]
          exact pow_ne_zero _ hℓ
        exact CurveTrace.open_constructible_Hc_vanishing (openCompl (pullback.fst f i)) c'' L
          (isConstructibleTorsion_of_isFiniteLocallyConstant hL.1) _ hn hN 3 (by decide)
      haveI : IsLocallyNoetherian X'' := LocallyOfFiniteType.isLocallyNoetherian (f := c'')
      haveI : CompactSpace X'' := QuasiCompact.compactSpace_of_compactSpace c''
      haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace (jCompl (pullback.fst f i))
      haveI : AlgebraicGeometry.IsNoetherian U := ⟨⟩
      haveI : PreconnectedSpace U := CurveDu.preconnectedSpace_openCompl (pullback.fst f i)
      haveI : ConnectedSpace U := { toNonempty := inferInstance }
      haveI : IsIntegral U := isIntegral_of_isOpenImmersion (jCompl (pullback.fst f i))
      refine bijective_dualMap_zero_of_goodEpis ℓ (pullback.fst f i) 1 Tr'.toAddMonoidHom
        P ?_ hvan G ⟨hG, hN⟩ r h
      intro L hL
      obtain ⟨N, hN⟩ := hL.2
      obtain ⟨t⟩ := CurveTrace.TrivializingCover.of_lcc hL.1
      haveI := t.finite
      haveI := t.etale
      haveI := t.connected
      haveI := t.finiteM
      haveI := t.surjective
      let p := TraceFormula.Finiteness.trace t.π L
      have : (restr t.π).Additive := Functor.additive_of_preserves_binary_products _
      have hM : (ℓ ^ N) • 𝟙 ((smallEtalePushforward t.π).obj ((restr t.π).obj L)) = 0 := by
        rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_id,
          ← Functor.map_nsmul, ← Functor.map_nsmul, hN, Functor.map_zero, Functor.map_zero]
      refine ⟨_, p, TraceFormula.Finiteness.epi_trace t.π t.surjective L, ?_,
        isFiniteLocallyConstant_kernel p
          (isFiniteLocallyConstant_pushforward_finiteEtale t.π (isFiniteLocallyConstant_restr t.π hL.1))
          hL.1, N, nsmul_id_kernel_eq_zero p _ hM⟩
      let j := jCompl (pullback.fst f i)
      have hsm₀ : SmoothOfRelativeDimension (0 + (0 + 1)) (t.π ≫ j ≫ c'') := inferInstance
      haveI : SmoothOfRelativeDimension 1 (t.π ≫ j ≫ c'') := by simpa only [Nat.zero_add] using hsm₀
      haveI : IsIntegral t.U' := CurveTrace.integral_of_connected_smooth_curve (t.π ≫ j ≫ c'')
      obtain ⟨Y, d, a, g, hY, hd, hs, ha, -, hgc, hag, hg, -⟩ :=
        CurveTrace.CurveExtension.exists_finite_compactified_cover c'' j t.π
      letI := hY
      letI := hd
      letI := hs
      letI := ha
      letI := hg
      let q := CurveTrace.CurveExtension.compactified_isPullback t.π a j g hag
      let ψ := q.isoPullback
      have hψ : ψ.hom ≫ pullback.fst j g = t.π := q.isoPullback_hom_fst
      have hfst : pullback.fst j g = ψ.inv ≫ t.π := by
        rw [← hψ, Iso.inv_hom_id_assoc]
      haveI : AlgebraicGeometry.Etale (pullback.fst j g) := by rw [hfst]; infer_instance
      haveI : Surjective (pullback.fst j g) := by rw [hfst]; infer_instance
      haveI : Nonempty (openCompl (pullback.fst g (pullback.fst f i))).toScheme :=
        ⟨(FinPush.phiOpen (pullback.fst f i) g).hom (ψ.hom (Classical.arbitrary t.U'))⟩
      haveI : IsFinite (pullback.fst g (pullback.fst f i) ≫ d) := by
        rw [← hgc, ← Category.assoc, pullback.condition, Category.assoc]
        infer_instance
      let G₁ := (smallEtalePushforward ψ.hom).obj ((restr t.π).obj L)
      let eG : G₁ ≅ const (pullback j g) t.M :=
        (smallEtalePushforward ψ.hom).mapIso ((restrIsoPullback t.π).app L ≪≫ t.iso) ≪≫
          (pushforwardCongr (IsIso.inv_inv (f := ψ.hom)).symm).app _ ≪≫ constPushIso (inv ψ.hom) t.M
      let E : (smallEtalePushforward t.π).obj ((restr t.π).obj L) ≅
          (smallEtalePushforward (pullback.fst j g)).obj G₁ :=
        (pushforwardCongr hψ.symm).app _ ≪≫
          ((smallEtalePushforwardComp ψ.hom (pullback.fst j g)).app _).symm
      let TrY := AddEquiv.ofBijective _
        (TrC2.trStep1_bijective ℓ c'' (pullback.fst f i) hℓ Tr' d g hgc)
      intro k hk
      refine dualAt_of_iso ℓ (pullback.fst f i) 1 Tr'.toAddMonoidHom E 0
        (fun k hk => FinPush.bijective_dualMap_step1' ℓ (pullback.fst f i) g 1
          Tr'.toAddMonoidHom G₁ k 0 hk ?_) k hk
      refine dualAt_of_iso ℓ (pullback.fst g (pullback.fst f i)) 1 TrY.toAddMonoidHom
        ((FinPush.Tφ (pullback.fst f i) g).mapIso eG ≪≫
          constIso (FinPush.phiOpen (pullback.fst f i) g).inv t.M) 0 ?_ k hk
      refine dualAt_const_of_lam ℓ (pullback.fst g (pullback.fst f i)) 1 TrY.toAddMonoidHom 0
        (fun m k hk => ?_) t.M (t.nsmul_id_coeff hN)
      obtain rfl : k = 2 := by omega
      exact (degZero_iff ℓ (pullback.fst g (pullback.fst f i)) 1 TrY.toAddMonoidHom _).mp
        (CurveDu.degZeroDuality_const' ℓ d (pullback.fst g (pullback.fst f i)) hℓ TrY m)
  have hfinite := finite_compactH1_lam_dual c'' (pullback.fst f i) ℓ hℓ ν
  have degreeOneCard :
    Nat.card (SmallEtaleCohomology X'' ((shriek (jCompl (pullback.fst f i))).obj
        (const (openCompl (pullback.fst f i)).toScheme (Lam.{0} ℓ ν))) 1 →+ QlZl ℓ) ≤
      Nat.card (Ext (const (openCompl (pullback.fst f i)).toScheme (Lam.{0} ℓ ν))
        (qSh ℓ (openCompl (pullback.fst f i)).toScheme) 1) := by
    by_cases he : IsEmpty (openCompl (pullback.fst f i)).toScheme
    · letI := he
      have hb := dualAt_of_isZero ℓ (pullback.fst f i) 1
        (FinPush.trStep1 ℓ i f (ShriekFin.shriekIsoPushforward _) (2 * 1) Tr.toAddMonoidHom)
        (ShriekFin.isZero_of_isEmpty_scheme
          (const (openCompl (pullback.fst f i)).toScheme (Lam.{0} ℓ ν))) 1 1 rfl
      exact (Nat.card_congr (Equiv.ofBijective _ hb)).ge
    · by_cases hj : IsIso (jCompl (pullback.fst f i))
      · letI := hj
        exact card_compactH1_lam_dual_of_isIso_jCompl c'' (pullback.fst f i) ℓ hℓ ν
      ·
        haveI : Nonempty (openCompl (pullback.fst f i)).toScheme := not_isEmpty_iff.mp he
        haveI : Nonempty ↥(pullback f i) := nonemptyBoundary hj
        exact card_compactH1_lam_dual_of_boundary c'' (pullback.fst f i) ℓ hℓ ν
  exact ⟨degreeZero, ⟨hfinite, degreeOneCard⟩, degreeTwo⟩

end Curve

end WeilConjectures.PoincareDuality
end

end
