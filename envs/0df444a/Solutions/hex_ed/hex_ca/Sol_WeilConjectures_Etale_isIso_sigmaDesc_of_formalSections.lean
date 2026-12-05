-- Prove2me | solution 1 for WeilConjectures.Etale.isIso_sigmaDesc_of_formalSections
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:12:02.491569+00:00
-- url     : https://prove2.me/submissions/a40f9c91-c7c1-4bd3-b1db-9fc6edd6da3c

import Mathlib
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations
import Definitions.hex_e6.hex_23.Def_WeilConjectures_Etale_LevelSectionRestrictDefs
import Theorems.hex_77.hex_95.Thm_PowerSeries_noetherian_normal_domain
import Theorems.hex_07.hex_d1.Thm_AlgebraicGeometry_isOpenImmersion_and_isClosedImmersion_of_comp_eq_id

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isIso_sigmaDesc_of_formalSections`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale.FormalCoverTrivializations

namespace WeilConjectures.Etale

/-- $r$ sections extending a level zero trivialization trivialize $E$ -/
theorem _root_.solution {A : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A]
    (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale) (r : ℕ) [IsFinite E.hom]
    (h0 : Nonempty (level U 0)) (e0 : Trivialization U E r 0)
    (σ : Fin r → (U.toScheme ⟶ E.left)) (hσ : ∀ i, σ i ≫ E.hom = 𝟙 _)
    (hσ0 : ∀ i, levelInclusion U 0 ≫ σ i = levelSection U E r 0 e0 i) :
    IsIso (Sigma.desc σ) := by
  obtain ⟨x0⟩ := h0
  haveI : IsDomain (PowerSeries A) := (PowerSeries.noetherian_normal_domain A).1
  haveI : Nonempty U := ⟨(levelInclusion U 0).base x0⟩
  haveI : IsIntegral U.toScheme := inferInstance
  haveI : ConnectedSpace U.toScheme := inferInstance
  haveI : Etale E.hom := E.prop
  have hoc : ∀ i, IsOpenImmersion (σ i) ∧ IsClosedImmersion (σ i) := fun i ↦
    isOpenImmersion_and_isClosedImmersion_of_comp_eq_id E.hom (σ i) (hσ i)
  have hclopen : ∀ i, IsClopen (Set.range (σ i)) := by
    intro i
    haveI := (hoc i).1
    haveI := (hoc i).2
    exact ⟨(σ i).isClosedEmbedding.isClosed_range, (σ i).isOpenEmbedding.isOpen_range⟩
  have hret : ∀ i x, E.hom (σ i x) = x := by
    intro i x
    rw [← Scheme.Hom.comp_apply, hσ i]
    rfl
  have hinv : ∀ p, e0.inv.left (e0.hom.left p) = p := by
    intro p
    have h : e0.hom.left ≫ e0.inv.left = 𝟙 _ := by
      exact congrArg (fun φ ↦ φ.left) e0.hom_inv_id
    rw [← Scheme.Hom.comp_apply, h]
    rfl
  have hinje : Function.Injective e0.inv.left := by
    intro p q hpq
    have h : e0.inv.left ≫ e0.hom.left = 𝟙 _ := by
      exact congrArg (fun φ ↦ φ.left) e0.inv_hom_id
    have := congrArg e0.hom.left hpq
    rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h] at this
  haveI : IsClosedImmersion (quotientInclusion (A := A) 0) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  haveI : IsClosedImmersion (levelInclusion U 0) :=
    MorphismProperty.pullback_fst (P := @IsClosedImmersion) _ _ inferInstance
  haveI : IsClosedImmersion (pullback.fst E.hom (levelInclusion U 0)) :=
    MorphismProperty.pullback_fst (P := @IsClosedImmersion) _ _ inferInstance
  have hinjfst : Function.Injective (pullback.fst E.hom (levelInclusion U 0)) :=
    (pullback.fst E.hom (levelInclusion U 0)).isClosedEmbedding.injective
  have hsep : ∀ i j x1, levelSection U E r 0 e0 i x1 = levelSection U E r 0 e0 j x1 → i = j := by
    intro i j x1 h
    simp only [levelSection, Scheme.Hom.comp_apply] at h
    have h' := hinje (hinjfst h)
    exact (Sigma.mk.inj_iff.mp ((sigmaι_eq_iff (fun _ : Fin r ↦ level U 0) i j x1 x1).1 h')).1
  have hdisj : Pairwise (Function.onFun Disjoint fun i ↦ Set.range (σ i)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨y, rfl⟩ ⟨x, hx⟩
    have hxy : x = y := by
      have := congrArg E.hom hx
      rwa [hret, hret] at this
    subst hxy
    have hS : IsClopen ((σ j) ⁻¹' Set.range (σ i)) := (hclopen i).preimage (σ j).continuous
    have hSu := hS.eq_univ ⟨x, x, hx.symm⟩
    have hx1 : (levelInclusion U 0) x0 ∈ (σ j) ⁻¹' Set.range (σ i) := by
      rw [hSu]; trivial
    obtain ⟨z, hz⟩ := hx1
    have hz' : z = (levelInclusion U 0) x0 := by
      have := congrArg E.hom hz
      rwa [hret, hret] at this
    subst hz'
    apply hij
    apply hsep i j x0
    rw [← hσ0, ← hσ0, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz]
  have hcov : ∀ p : E.left, ∃ k, p ∈ Set.range (σ k) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp⟩ := hcon
    have hC : IsClopen (⋃ k, Set.range (σ k))ᶜ :=
      (isClopen_iUnion_of_finite fun k ↦ hclopen k).compl
    have hCp : p ∈ (⋃ k, Set.range (σ k))ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      exact hp
    have hI : IsClopen (E.hom '' (⋃ k, Set.range (σ k))ᶜ) :=
      ⟨E.hom.isClosedMap _ hC.1, E.hom.isOpenMap _ hC.2⟩
    haveI : ConnectedSpace ((Functor.fromPUnit U.toScheme).obj E.right) :=
      inferInstanceAs (ConnectedSpace U.toScheme)
    have hIu := hI.eq_univ ⟨_, p, hCp, rfl⟩
    have hx0 : (levelInclusion U 0) x0 ∈ E.hom '' (⋃ k, Set.range (σ k))ᶜ := by
      rw [hIu]; trivial
    obtain ⟨c, hc, hce⟩ := hx0
    obtain ⟨q, hq1, -⟩ := Scheme.Pullback.exists_preimage_pullback c x0 hce
    obtain ⟨⟨k, x1⟩, hk⟩ := (sigmaMk (fun _ : Fin r ↦ level U 0)).surjective (e0.hom.left q)
    apply hc
    refine Set.mem_iUnion.2 ⟨k, (levelInclusion U 0) x1, ?_⟩
    rw [← Scheme.Hom.comp_apply, hσ0]
    simp only [levelSection, Scheme.Hom.comp_apply]
    rw [← sigmaMk_mk, hk]
    exact (congrArg _ (hinv q)).trans hq1
  haveI : ∀ i, IsOpenImmersion (σ i) := fun i ↦ (hoc i).1
  haveI : IsOpenImmersion (Sigma.desc σ) := isOpenImmersion_sigmaDesc _ σ hdisj
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  rw [eq_top_iff]
  intro p _
  obtain ⟨k, y, rfl⟩ := hcov p
  exact ⟨Sigma.ι (fun _ : Fin r ↦ U.toScheme) k y, by rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]⟩

end WeilConjectures.Etale
end

end
