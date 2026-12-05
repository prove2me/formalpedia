-- Prove2me | solution 1 for WeilConjectures.Etale.CurveCd.smooth_nu
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:31:25.44219+00:00
-- url     : https://prove2.me/submissions/31701cf5-33f8-4baa-9fe4-42cb614bc7fe

import Mathlib
import Definitions.hex_ca.hex_8f.Def_WeilConjectures_Etale_CurveCdReduced
import Theorems.hex_d4.hex_8a.Thm_WeilConjectures_Etale_CurveCd_clopen_induction
import Theorems.hex_6d.hex_a6.Thm_WeilConjectures_Etale_CurveCd_smooth_fromNormalization_of_integral

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.CurveCd.smooth_nu`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.CurveCd

open WeilConjectures.Etale WeilConjectures.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K]

section Skeleton

variable {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]

theorem smooth_of_isEmpty {X Y : Scheme.{0}} [IsEmpty X] (g : X ⟶ Y) : Smooth g :=
  IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) (ι := PEmpty.{1}) (fun i ↦ i.elim)
    (by ext x; exact isEmptyElim x) fun i ↦ i.elim

theorem smooth_fromNormalization_of_isEmpty {W : Scheme.{0}} [IsEmpty W] (f : W ⟶ Z)
    [QuasiCompact f] [QuasiSeparated f] : Smooth (f.fromNormalization ≫ c) := by
  refine IsZariskiLocalAtSource.of_openCover (P := @Smooth) f.normalizationOpenCover
    fun (U : Z.affineOpens) ↦ ?_
  letI := (f.app U.1).hom.toAlgebra
  haveI : IsEmpty (f.normalizationOpenCover.X U) := by
    change IsEmpty (PrimeSpectrum (integralClosure Γ(Z, U.1) Γ(W, f ⁻¹ᵁ U.1)))
    infer_instance
  exact smooth_of_isEmpty _

theorem smooth_fromNormalization_of_isCompl {X A B : Scheme.{0}} (f : X ⟶ Z) [QuasiCompact f]
    [QuasiSeparated f] (iA : A ⟶ X) (iB : B ⟶ X) [IsOpenImmersion iA] [IsOpenImmersion iB]
    [QuasiCompact iA] [QuasiCompact iB] (hc : IsCompl iA.opensRange iB.opensRange)
    (hA : Smooth ((iA ≫ f).fromNormalization ≫ c)) (hB : Smooth ((iB ≫ f).fromNormalization ≫ c)) :
    Smooth (f.fromNormalization ≫ c) := by
  let e := (nonempty_isColimit_binaryCofanMk_of_isCompl iA iB hc).some
  rw [← f.normalizationCoprodIso_inv_coprodDesc_fromNormalization e, Category.assoc,
    MorphismProperty.cancel_left_of_respectsIso (P := @Smooth)]
  refine IsZariskiLocalAtSource.of_openCover (P := @Smooth) (coprodOpenCover.{0, 0} _ _) ?_
  rintro (⟨⟩ | ⟨⟩)
  · simpa [coprodOpenCover] using hA
  · simpa [coprodOpenCover] using hB

/-- The normalization of a reduced proper curve in its smooth locus is smooth -/
theorem _root_.solution [IsReduced Z] (hdim : topologicalKrullDim Z ≤ 1) : Smooth (nu c ≫ c) := by
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian c
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace c
  haveI : IsNoetherian Z := {}
  let S := c.smoothLocus.toScheme
  let ιS : S ⟶ Z := c.smoothLocus.ι
  haveI : TopologicalSpace.NoetherianSpace S := by
    change TopologicalSpace.NoetherianSpace (c.smoothLocus : Set Z)
    infer_instance
  haveI : CompactSpace S := inferInstance
  haveI : IsNoetherian S := {}
  haveI hqc : ∀ W : S.Opens, QuasiCompact W.ι := fun W ↦ by
    haveI : TopologicalSpace.NoetherianSpace W.toScheme := by
      change TopologicalSpace.NoetherianSpace (W : Set S)
      infer_instance
    infer_instance
  haveI : Smooth (ιS ≫ c) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    ext x
    simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    exact x.2
  have hst : ∀ x : S, IsDomain (S.presheaf.stalk x) ∧ IsIntegrallyClosed (S.presheaf.stalk x) := by
    let e : Γ(Spec (.of K), ⊤) ≃+* K := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
    haveI : IsDomain Γ(Spec (.of K), ⊤) := MulEquiv.isDomain K e.toMulEquiv
    haveI : IsIntegrallyClosed Γ(Spec (.of K), ⊤) := IsIntegrallyClosed.of_equiv e.symm
    exact fun x ↦ AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk (ιS ≫ c) x
  have key : ∀ W : S.Opens, IsClopen (W : Set S) →
      Smooth ((W.ι ≫ ιS).fromNormalization ≫ c) := by
    refine clopen_induction (fun W ↦ Smooth ((W.ι ≫ ιS).fromNormalization ≫ c)) ?_ ?_ ?_
    · haveI : IsEmpty (⊥ : S.Opens).toScheme := by
        change IsEmpty (⊥ : S.Opens)
        exact ⟨fun x ↦ x.2⟩
      exact smooth_fromNormalization_of_isEmpty c _
    · intro W _ hW
      haveI : IsIntegral W.toScheme := isIntegral_of_isConnected (fun x ↦ (hst x).1) W hW
      have hWst : ∀ x : W.toScheme, IsIntegrallyClosed (W.toScheme.presheaf.stalk x) := fun x ↦ by
        haveI := (hst (W.ι x)).2
        exact IsIntegrallyClosed.of_equiv (asIso (W.ι.stalkMap x)).commRingCatIsoToRingEquiv
      exact smooth_fromNormalization_of_integral c (W.ι ≫ ιS) hWst hdim
    · intro A B _ _ hdisj hA hB
      let iA := S.homOfLE (le_sup_left : A ≤ A ⊔ B)
      let iB := S.homOfLE (le_sup_right : B ≤ A ⊔ B)
      haveI : QuasiCompact iA := by
        haveI : TopologicalSpace.NoetherianSpace A.toScheme := by
          change TopologicalSpace.NoetherianSpace (A : Set S)
          infer_instance
        infer_instance
      haveI : QuasiCompact iB := by
        haveI : TopologicalSpace.NoetherianSpace B.toScheme := by
          change TopologicalSpace.NoetherianSpace (B : Set S)
          infer_instance
        infer_instance
      have hc : IsCompl iA.opensRange iB.opensRange := by
        rw [Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE]
        constructor
        · rw [disjoint_iff]
          ext x
          simp only [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot,
            Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hxA hxB
          exact absurd (hdisj.le_bot ⟨hxA, hxB⟩) (by simp)
        · rw [codisjoint_iff]
          ext x
          simp only [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top, Set.mem_univ,
            iff_true]
          exact TopologicalSpace.Opens.mem_sup.mp x.2
      have eA : iA ≫ (A ⊔ B).ι ≫ ιS = A.ι ≫ ιS := by simp [iA]
      have eB : iB ≫ (A ⊔ B).ι ≫ ιS = B.ι ≫ ιS := by simp [iB]
      exact smooth_fromNormalization_of_isCompl c ((A ⊔ B).ι ≫ ιS) iA iB hc
        (by convert hA using 3) (by convert hB using 3)
  have hc : IsCompl (⊤ : S.Opens).ι.opensRange (⊥ : S.Opens).ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    exact isCompl_top_bot
  exact smooth_fromNormalization_of_isCompl c ιS (⊤ : S.Opens).ι (⊥ : S.Opens).ι hc
    (key ⊤ isClopen_univ) (key ⊥ isClopen_empty)

end Skeleton

end WeilConjectures.Etale.CurveCd
end

end
