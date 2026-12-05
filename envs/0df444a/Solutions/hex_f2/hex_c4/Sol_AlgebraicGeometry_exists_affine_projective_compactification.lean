-- Prove2me | solution 1 for AlgebraicGeometry.exists_affine_projective_compactification
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:29.550216+00:00
-- url     : https://prove2.me/submissions/36cbc92d-3d1a-4575-b876-33e6ed8efadd

import Mathlib
import Definitions.hex_78.hex_c8.Def_AlgebraicGeometry_ProjSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.exists_affine_projective_compactification`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma scheme_image_of_quasicompact_immersion
    {X P : Scheme.{u}} (g : X ⟶ P)
    [instImmersion : IsImmersion g] [instCompact : QuasiCompact g] :
    IsOpenImmersion g.toImage ∧ IsClosedImmersion g.imageι ∧
      Set.range g.imageι = closure (Set.range g) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [Scheme.Hom.imageι, Scheme.IdealSheafData.range_subschemeι,
    Scheme.Hom.support_ker]

private lemma finite_type_affine_closed_embedding
    (k : Type u) [fieldK : Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [affineX : IsAffine X]
    [finiteTypeF : LocallyOfFiniteType f] :
    ∃ (n : ℕ) (e : X ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k))),
      IsClosedImmersion e ∧
        e ≫ (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) = f := by
  let a : k →+* Γ(X, ⊤) :=
    f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  letI algA : Algebra k Γ(X, ⊤) := a.toAlgebra
  have ha : a.FiniteType :=
    (HasRingHomProperty.appTop (P := @LocallyOfFiniteType) f finiteTypeF).comp
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  letI finiteA : Algebra.FiniteType k Γ(X, ⊤) := ha
  obtain ⟨n, q₀, hq₀⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp finiteA
  let q : MvPolynomial (ULift.{u} (Fin n)) k →ₐ[k] Γ(X, ⊤) :=
    q₀.comp (MvPolynomial.renameEquiv k (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)).toAlgHom
  have hq : Function.Surjective q :=
    hq₀.comp (MvPolynomial.renameEquiv k (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)).surjective
  let e := X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom q.toRingHom) ≫
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (.of k)).inv
  letI closedQ : IsClosedImmersion (Spec.map (CommRingCat.ofHom q.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hq
  have hC : q.toRingHom.comp MvPolynomial.C = a := q.comp_algebraMap
  refine ⟨n, e, inferInstance, ?_⟩
  dsimp only [e]
  rw [Category.assoc, Category.assoc, AffineSpace.SpecIso_inv_over,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, hC]
  have hspec : Spec.map (CommRingCat.ofHom a) =
      Spec.map f.appTop ≫ (Spec (.of k)).isoSpec.inv := by
    rw [Scheme.isoSpec_Spec_inv]
    simp only [a, CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, Spec.map_comp]
  rw [hspec, ← Category.assoc, Scheme.isoSpec_hom_naturality]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

private abbrev compactificationGrading (k : Type u) [ringK : CommRing k] (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

private abbrev compactificationChartRing (k : Type u) [ringK : CommRing k] (n : ℕ)
    (i : Fin (n + 1)) :=
  HomogeneousLocalization.Away (compactificationGrading k n) (MvPolynomial.X i)

private abbrev compactificationRatio (k : Type u) [ringK : CommRing k] (n : ℕ)
    (i j : Fin (n + 1)) : compactificationChartRing k n i :=
  ProjSpace.ratio k n i j

private lemma compactification_coordinate_mem_one
    (k : Type u) [ringK : CommRing k] (n : ℕ) (i : Fin (n + 1)) :
    (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) k) ∈
      compactificationGrading k n 1 :=
  (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X k i)

section StandardChartAlgebra

open MvPolynomial HomogeneousLocalization
variable (k : Type u) [ringK : CommRing k] (n : ℕ)

private lemma compactification_eval_ratio_eq_mk
    (i : Fin (n + 1)) (m : ℕ) (x : MvPolynomial (Fin (n + 1)) k)
    (hx : x ∈ compactificationGrading k n (m • 1)) :
    eval₂ (algebraMap k (compactificationChartRing k n i))
      (compactificationRatio k n i) x =
        Away.mk (compactificationGrading k n)
          (compactification_coordinate_mem_one k n i) m x hx := by
  let ι := algebraMap (MvPolynomial (Fin (n + 1)) k)
    (Localization.Away (X i : MvPolynomial (Fin (n + 1)) k))
  let ν := algebraMap (compactificationChartRing k n i)
    (Localization.Away (X i : MvPolynomial (Fin (n + 1)) k))
  have hxi : (X i : MvPolynomial (Fin (n + 1)) k) ∈ Submonoid.powers (X i) :=
    Submonoid.mem_powers _
  let v : Localization.Away (X i : MvPolynomial (Fin (n + 1)) k) :=
    IsLocalization.mk' _ (1 : MvPolynomial (Fin (n + 1)) k) ⟨X i, hxi⟩
  have hbase : ν.comp (algebraMap k (compactificationChartRing k n i)) =
      ι.comp (MvPolynomial.C : k →+* MvPolynomial (Fin (n + 1)) k) := by
    ext c
    change Localization.mk (MvPolynomial.C c) 1 = _
    rw [Localization.mk_one_eq_algebraMap]
    rfl
  have hratio : ∀ j, ν (compactificationRatio k n i j) = ι (X j) * v := by
    intro j
    change Localization.mk _ _ = _
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
    congr 2
    exact Subtype.ext (pow_one _)
  have hrhs : ν (Away.mk (compactificationGrading k n)
      (compactification_coordinate_mem_one k n i) m x hx) = ι x * v ^ m := by
    change Localization.mk _ _ = _
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one,
      ← IsLocalization.mk'_pow, one_pow]
    rfl
  have hhom : x.IsHomogeneous m := by
    simpa using (mem_homogeneousSubmodule _ _).mp hx
  apply val_injective
  rw [← HomogeneousLocalization.algebraMap_apply, ← HomogeneousLocalization.algebraMap_apply]
  change ν _ = ν _
  rw [eval₂_comp_left, hbase, hrhs]
  simp_rw [Function.comp_def, hratio]
  conv_lhs => rw [x.as_sum]
  conv_rhs => rw [x.as_sum]
  rw [eval₂_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : ∑ j, s j = m := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hhom (mem_support_iff.mp hs)
  rw [eval₂_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg,
    map_mul, map_prod, map_pow, RingHom.comp_apply]
  ring

private lemma compactification_chart_hom_ext
    {L : Type u} [ringL : CommRing L] {σ : k →+* L} {i : Fin (n + 1)}
    {φ ψ : compactificationChartRing k n i →+* L}
    (hφ : φ.comp (algebraMap k _) = σ)
    (hψ : ψ.comp (algebraMap k _) = σ)
    (h : ∀ j, φ (compactificationRatio k n i j) =
      ψ (compactificationRatio k n i j)) : φ = ψ := by
  ext z
  obtain ⟨m, x, hx, rfl⟩ := Away.mk_surjective
    (compactificationGrading k n) (compactification_coordinate_mem_one k n i) z
  rw [← compactification_eval_ratio_eq_mk k n i m x hx,
    eval₂_comp_left, eval₂_comp_left, hφ, hψ]
  congr 1
  funext j
  exact h j

variable {k n}
variable {L : Type u} [ringL : CommRing L]

private def compactificationChartEval (σ : k →+* L)
    (i : Fin (n + 1)) (v : Fin (n + 1) → L) (hv : v i = 1) :
    compactificationChartRing k n i →+* L :=
  (IsLocalization.Away.lift (S := Localization.Away (X i : MvPolynomial (Fin (n + 1)) k))
    (X i : MvPolynomial (Fin (n + 1)) k) (g := eval₂Hom σ v) (by simp [hv])).comp
      (algebraMap (compactificationChartRing k n i)
        (Localization.Away (X i : MvPolynomial (Fin (n + 1)) k)))

private lemma compactification_chart_eval_ratio (σ : k →+* L)
    (i : Fin (n + 1)) (v : Fin (n + 1) → L) (hv : v i = 1) (j : Fin (n + 1)) :
    compactificationChartEval σ i v hv (compactificationRatio k n i j) = v j := by
  simp [compactificationChartEval, compactificationRatio, ProjSpace.ratio,
    Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec, hv]

private lemma compactification_chart_eval_base (σ : k →+* L)
    (i : Fin (n + 1)) (v : Fin (n + 1) → L) (hv : v i = 1) :
    (compactificationChartEval σ i v hv).comp
      (algebraMap k (compactificationChartRing k n i)) = σ := by
  ext c
  have h : val (algebraMap k (compactificationChartRing k n i) c) =
      algebraMap (MvPolynomial (Fin (n + 1)) k)
        (Localization.Away (X i : MvPolynomial (Fin (n + 1)) k)) (MvPolynomial.C c) := by
    change Localization.mk (MvPolynomial.C c) 1 = _
    rw [Localization.mk_one_eq_algebraMap]
  simp [compactificationChartEval, h, IsLocalization.Away.lift_eq]

private lemma compactification_ratio_self (i : Fin (n + 1)) :
    compactificationRatio k n i i = 1 := by
  apply val_injective
  simp [compactificationRatio, ProjSpace.ratio]

end StandardChartAlgebra

section LastChart
open MvPolynomial HomogeneousLocalization
variable (k : Type u) [ringK : CommRing k] (n : ℕ)

private abbrev compactificationChartVector : Fin (n + 1) → MvPolynomial (Fin n) k :=
  Fin.lastCases 1 MvPolynomial.X

private abbrev compactificationChartForward :
    compactificationChartRing k n (Fin.last n) →+* MvPolynomial (Fin n) k :=
  compactificationChartEval (MvPolynomial.C : k →+* MvPolynomial (Fin n) k)
    (Fin.last n) (compactificationChartVector k n) (by simp [compactificationChartVector])

private abbrev compactificationChartBackward :
    MvPolynomial (Fin n) k →+* compactificationChartRing k n (Fin.last n) :=
  eval₂Hom (algebraMap k _) (fun j => compactificationRatio k n (Fin.last n) j.castSucc)

private lemma compactification_chart_forward_base :
    (compactificationChartForward k n).comp (algebraMap k _) = MvPolynomial.C :=
  compactification_chart_eval_base _ _ _ _

private lemma compactification_chart_forward_backward :
    (compactificationChartForward k n).comp (compactificationChartBackward k n) =
      RingHom.id _ := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, RingHom.id_apply, compactificationChartBackward, eval₂Hom_C]
    exact RingHom.congr_fun (compactification_chart_forward_base k n) c
  · simp only [RingHom.comp_apply, RingHom.id_apply, compactificationChartBackward, eval₂Hom_X']
    rw [compactificationChartForward, compactification_chart_eval_ratio]
    simp [compactificationChartVector]

private lemma compactification_chart_backward_forward :
    (compactificationChartBackward k n).comp (compactificationChartForward k n) =
      RingHom.id _ := by
  refine compactification_chart_hom_ext k n
    (σ := algebraMap k (compactificationChartRing k n (Fin.last n))) ?_
      (RingHom.id_comp _) (fun j => ?_)
  · rw [RingHom.comp_assoc, compactification_chart_forward_base]
    exact MvPolynomial.eval₂Hom_comp_C _ _
  · rw [RingHom.comp_apply, compactificationChartForward,
      compactification_chart_eval_ratio, RingHom.id_apply]
    induction j using Fin.lastCases with
    | last => simp [compactificationChartVector, compactification_ratio_self]
    | cast j => simp [compactificationChartVector]

private def compactificationChartEquiv :
    compactificationChartRing k n (Fin.last n) ≃+* MvPolynomial (Fin n) k :=
  RingEquiv.ofRingHom (compactificationChartForward k n) (compactificationChartBackward k n)
    (compactification_chart_forward_backward k n) (compactification_chart_backward_forward k n)

private def compactificationStandardChart :
    𝔸(ULift.{u} (Fin n); Spec (.of k)) ⟶ Proj (compactificationGrading k n) :=
  (AffineSpace.SpecIso (ULift.{u} (Fin n)) (.of k)).hom ≫
    Spec.map (MvPolynomial.renameEquiv k
      (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)).symm.toRingEquiv.toCommRingCatIso.hom ≫
    Spec.map (compactificationChartEquiv k n).toCommRingCatIso.hom ≫
      Proj.awayι (compactificationGrading k n) (MvPolynomial.X (Fin.last n))
        (compactification_coordinate_mem_one k n (Fin.last n)) one_pos

private lemma compactification_standard_chart_open :
    IsOpenImmersion (compactificationStandardChart k n) := by
  unfold compactificationStandardChart
  infer_instance

private lemma compactification_standard_chart_range :
    Set.range (compactificationStandardChart k n) =
      (Proj.basicOpen (compactificationGrading k n) (MvPolynomial.X (Fin.last n)) :
        Set (Proj (compactificationGrading k n))) := by
  letI openChart : IsOpenImmersion (compactificationStandardChart k n) :=
    compactification_standard_chart_open k n
  have h : (compactificationStandardChart k n).opensRange =
      Proj.basicOpen (compactificationGrading k n) (MvPolynomial.X (Fin.last n)) :=
    (Scheme.Hom.opensRange_comp_of_isIso _ _).trans
      ((Scheme.Hom.opensRange_comp_of_isIso _ _).trans
        ((Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)))
  rw [← Scheme.Hom.coe_opensRange, h]

private lemma compactification_chart_away_over :
    Proj.awayι (compactificationGrading k n) (MvPolynomial.X (Fin.last n))
        (compactification_coordinate_mem_one k n (Fin.last n)) one_pos ≫ ProjSpace.π k n =
      Spec.map (CommRingCat.ofHom
        (algebraMap k (compactificationChartRing k n (Fin.last n)))) := by
  unfold ProjSpace.π
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

private lemma compactification_standard_chart_over :
    compactificationStandardChart k n ≫ ProjSpace.π k n =
      (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) := by
  rw [compactificationStandardChart, Category.assoc, Category.assoc, Category.assoc,
    compactification_chart_away_over, ← Spec.map_comp, ← Spec.map_comp]
  have h : (CommRingCat.ofHom (algebraMap k (compactificationChartRing k n (Fin.last n))) ≫
      (compactificationChartEquiv k n).toCommRingCatIso.hom) ≫
      (MvPolynomial.renameEquiv k
        (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)).symm.toRingEquiv.toCommRingCatIso.hom =
        CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin n)) k) := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun c => ?_
    have hc := RingHom.congr_fun (compactification_chart_forward_base k n) c
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at hc ⊢
    change (MvPolynomial.renameEquiv k (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)).symm
      ((compactificationChartForward k n) (algebraMap k _ c)) = MvPolynomial.C c
    rw [hc]
    simp
  rw [h]
  exact ((Iso.inv_comp_eq _).mp (AffineSpace.SpecIso_inv_over
    (n := ULift.{u} (Fin n)) (.of k))).symm

end LastChart

private lemma compactification_scheme_image_integral
    {X Y : Scheme.{u}} (g : X ⟶ Y)
    [integralX : IsIntegral X] [qcG : QuasiCompact g] : IsIntegral g.image := by
  letI reducedChart (U : Y.affineOpens) :
      IsReduced (g.ker.subschemeCover.openCover.X U) := by
    let phi : (Γ(Y, U) ⧸ g.ker.ideal U) →+* Γ(X, g ⁻¹ᵁ U) :=
      Ideal.Quotient.lift _ (g.app U).hom (by
        intro a ha
        apply RingHom.mem_ker.mp
        simpa only [Scheme.Hom.ker_apply] using ha)
    have hphi : Function.Injective phi :=
      RingHom.lift_injective_of_ker_le_ideal _ _ (by
        simpa only [Scheme.Hom.ker_apply] using
          (le_refl (RingHom.ker (g.app U).hom)))
    letI reducedQuotient : _root_.IsReduced (Γ(Y, U) ⧸ g.ker.ideal U) :=
      isReduced_of_injective phi hphi
    change IsReduced (Spec (CommRingCat.of (Γ(Y, U) ⧸ g.ker.ideal U)))
    infer_instance
  letI reducedImage : IsReduced g.image :=
    @IsReduced.of_openCover g.image g.ker.subschemeCover.openCover (fun U => reducedChart U)
  have hrange : IsIrreducible (Set.range g.toImage) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ X).image g.toImage
        g.toImage.continuous.continuousOn
  have hwhole : IsIrreducible (Set.univ : Set g.image) := by
    rw [← g.toImage.denseRange.closure_range]
    exact hrange.closure
  letI irreducibleImage : IrreducibleSpace g.image :=
    (irreducibleSpace_def g.image).mpr hwhole
  exact isIntegral_of_irreducibleSpace_of_isReduced g.image

/-- An affine variety is open in its projective closure -/
theorem _root_.solution
    (k : Type u) [instField : Field k] [instAlgClosed : IsAlgClosed k]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [instIntegral : IsIntegral X] [instAffine : IsAffine X]
    [instFiniteType : LocallyOfFiniteType f] :
    ∃ (n : ℕ)
      (chart : 𝔸(ULift.{u} (Fin n); Spec (.of k)) ⟶
        Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
      (e : X ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k))),
      IsOpenImmersion chart ∧
      Set.range chart =
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
          (MvPolynomial.X (Fin.last n)) : Set
            (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))) ∧
      chart ≫ ProjSpace.π k n = (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) ∧
      IsClosedImmersion e ∧
      e ≫ (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) = f ∧
      IsOpenImmersion (e ≫ chart).toImage ∧
      IsIntegral (e ≫ chart).image ∧
      IsClosedImmersion (e ≫ chart).imageι ∧
      Set.range (e ≫ chart).imageι = closure (Set.range (e ≫ chart)) := by
  obtain ⟨n, e, hclosed, he⟩ := finite_type_affine_closed_embedding k X f
  let chart := compactificationStandardChart k n
  letI chartOpen : IsOpenImmersion chart := compactification_standard_chart_open k n
  letI embeddingClosed : IsClosedImmersion e := hclosed
  let g := e ≫ chart
  letI immersionG : IsImmersion g := by
    dsimp only [g]
    infer_instance
  letI compactG : QuasiCompact g := inferInstance
  obtain ⟨hopen, hclosedImage, hrange⟩ := scheme_image_of_quasicompact_immersion g
  refine ⟨n, chart, e, chartOpen, compactification_standard_chart_range k n,
    compactification_standard_chart_over k n, hclosed, he, hopen,
    compactification_scheme_image_integral g, hclosedImage, hrange⟩

end AlgebraicGeometry
end

end
