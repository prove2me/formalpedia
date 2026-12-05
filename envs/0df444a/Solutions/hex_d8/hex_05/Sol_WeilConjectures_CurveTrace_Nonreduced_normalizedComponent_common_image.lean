-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.normalizedComponent_common_image
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:18.000155+00:00
-- url     : https://prove2.me/submissions/50720997-cc1b-4c5f-a3d8-7033ff6d9dcf

import Mathlib
import Theorems.hex_a7.hex_b4.Thm_WeilConjectures_TraceFormula_Finiteness_exists_lift_of_isReduced
import Theorems.hex_05.hex_6b.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponent_range_comp_reduction
import Theorems.hex_a1.hex_46.Thm_WeilConjectures_CurveTrace_Nonreduced_reductionInclusion_isHomeomorph

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.normalizedComponent_common_image`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem separated_of_finite_surj
    {X Y S : Scheme.{0}} (a : X ⟶ Y) [IsFinite a] (hSurj : Function.Surjective a)
    (p : Y ⟶ S) [IsSeparated (a ≫ p)] : IsSeparated p := by
  let u := a ≫ p
  let g : pullback u u ⟶ pullback p p :=
    pullback.map u u p p a a (𝟙 S) (Category.comp_id u) (Category.comp_id u)
  have hfin : IsFinite g := MorphismProperty.pullbackMap
    (P := @IsFinite) (inferInstanceAs (IsFinite a)) (inferInstanceAs (IsFinite a)) rfl rfl
  have hdiag : pullback.diagonal u ≫ g = a ≫ pullback.diagonal p := by
    have hg₁ : g ≫ pullback.fst p p = pullback.fst u u ≫ a :=
      pullback.lift_fst _ _ _
    have hg₂ : g ≫ pullback.snd p p = pullback.snd u u ≫ a :=
      pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · rw [Category.assoc, hg₁, pullback.diagonal_fst_assoc,
        Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, hg₂, pullback.diagonal_snd_assoc,
        Category.assoc, pullback.diagonal_snd, Category.comp_id]
  have hc : IsClosed (Set.range (a ≫ pullback.diagonal p)) := by
    rw [← hdiag, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact g.isClosedMap _ (pullback.diagonal u).isClosedMap.isClosed_range
  have hEq : Set.range (a ≫ pullback.diagonal p) = Set.range (pullback.diagonal p) := by
    change Set.range ((pullback.diagonal p) ∘ a) = _
    rw [Set.range_comp, hSurj.range_eq, Set.image_univ]
  exact ⟨IsClosedImmersion.of_isPreimmersion (pullback.diagonal p) (hEq ▸ hc)⟩

/-- Two normalizations of a component map to a common closed curve in the reduction -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}} {j : X ⟶ P}
    {p : P ⟶ Spec (.of k)}
    (D E : NormalizedComponents j p) (i : irreducibleComponents X) :
    ∃ (C : Scheme.{0}) (v : C ⟶ reduction P) (_ : IsClosedImmersion v)
      (a : D.curve i ⟶ C) (b : E.curve i ⟶ C),
      a ≫ v = D.map i ∧ b ≫ v = E.map i ∧ IsSeparated (v ≫ reductionInclusion P ≫ p) := by
  let a0 := D.map i
  let b0 := E.map i
  have : IsFinite a0 := D.finite i
  have : IsFinite b0 := E.finite i
  have : IsIntegral (D.curve i) := D.integral i
  have : IsIntegral (E.curve i) := E.integral i
  have hcomp : Set.range (a0 ≫ reductionInclusion P) = Set.range (b0 ≫ reductionInclusion P) :=
    (normalizedComponent_range_comp_reduction D i).trans
      (normalizedComponent_range_comp_reduction E i).symm
  have hRange : Set.range a0 = Set.range b0 := by
    ext x
    constructor
    · rintro ⟨z,hz⟩
      have h : reductionInclusion P x ∈ Set.range (a0 ≫ reductionInclusion P) :=
        ⟨z,by simp only [Scheme.Hom.comp_apply,hz]⟩
      rw [hcomp] at h
      obtain ⟨w,hw⟩ := h
      exact ⟨w,(reductionInclusion_isHomeomorph P).injective hw⟩
    · rintro ⟨z,hz⟩
      have h : reductionInclusion P x ∈ Set.range (b0 ≫ reductionInclusion P) :=
        ⟨z,by simp only [Scheme.Hom.comp_apply,hz]⟩
      rw [← hcomp] at h
      obtain ⟨w,hw⟩ := h
      exact ⟨w,(reductionInclusion_isHomeomorph P).injective hw⟩
  let I := Scheme.IdealSheafData.vanishingIdeal
    (⟨Set.range a0, a0.isClosedMap.isClosed_range⟩ : TopologicalSpace.Closeds (reduction P))
  let v := I.subschemeι
  have hV : Set.range v = Set.range a0 := by
    change Set.range I.subschemeι.base = _
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨a,ha⟩ := WeilConjectures.TraceFormula.Finiteness.exists_lift_of_isReduced v a0 (by rw [hV])
  obtain ⟨b,hb⟩ := WeilConjectures.TraceFormula.Finiteness.exists_lift_of_isReduced v b0 (by rw [hV,hRange])
  have haF : IsFinite (a ≫ v) := ha.symm ▸ inferInstanceAs (IsFinite a0)
  have : IsFinite a := IsFinite.of_comp a v
  have hSurj : Function.Surjective a := by
    intro x
    have h : v x ∈ Set.range a0 := hV ▸ ⟨x,rfl⟩
    obtain ⟨z,hz⟩ := h
    refine ⟨z,v.isClosedEmbedding.injective ?_⟩
    change (a ≫ v) z = _
    rw [ha,hz]
  let c := v ≫ reductionInclusion P ≫ p
  have : IsProper (a ≫ c) := by
    change IsProper (a ≫ v ≫ reductionInclusion P ≫ p)
    rw [← Category.assoc a v,ha]
    exact D.proper i
  exact ⟨I.subscheme,v,inferInstance,a,b,ha,hb,separated_of_finite_surj a hSurj c⟩

end WeilConjectures.CurveTrace.Nonreduced
end

end
