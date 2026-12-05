-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_chart_vanishingIdeal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:33:20.702169+00:00
-- url     : https://prove2.me/submissions/4a6fda54-11db-487c-9ce4-f5ef5c3ac62d

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_chart_vanishingIdeal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

section ChartG1

variable {A : Type}
  [CommRing A]
  {U' : Scheme.{0}}
  (i j : Fin 2)
  (B0 : Type)
  [CommRing B0]
  [Algebra A B0]
  (B' : Type)
  [CommRing B']
  [IsDomain B']
  (K' : Type)
  [Field K']

end ChartG1

section Boundary

set_option backward.isDefEq.respectTransparency false in

/-- An affine chart of a reduced closed subscheme -/
theorem _root_.solution {X : Scheme.{0}} {N : Type} [CommRing N]
    (ι : Spec (.of N) ⟶ X) [IsOpenImmersion ι] (S : TopologicalSpace.Closeds X) (g : N)
    (hS : ι ⁻¹' (S : Set X) = {x | g ∈ x.asIdeal}) :
    ∃ κ : Spec (.of (N ⧸ (Ideal.span {g}).radical)) ⟶
        (Scheme.IdealSheafData.vanishingIdeal S).subscheme,
      IsOpenImmersion κ ∧
      κ ≫ (Scheme.IdealSheafData.vanishingIdeal S).subschemeι =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ ι ∧
      Set.range κ = (Scheme.IdealSheafData.vanishingIdeal S).subschemeι ⁻¹' Set.range ι := by
  set I := Scheme.IdealSheafData.vanishingIdeal S
  let U : X.affineOpens := ⟨ι.opensRange, isAffineOpen_opensRange ι⟩
  let e : Spec (.of N) ≅ Spec Γ(X, U.1) := ι.isoOpensRange ≪≫ U.2.isoSpec
  let i : Γ(X, U.1) ≅ CommRingCat.of N := (Scheme.Spec.preimageIso e).unop
  have hi : Spec.map i.hom = e.hom := by simp [i, ← Scheme.Spec_map]
  have hφ : Spec.map i.hom ≫ U.2.fromSpec = ι := by
    rw [hi, ← IsAffineOpen.isoSpec_inv_ι]
    simp only [e, Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]
    exact ι.isoOpensRange_hom_ι
  let e' : Γ(X, U.1) ≃+* N := i.commRingCatIsoToRingEquiv
  have hmap : (Ideal.span {g}).radical = Ideal.map e' (I.ideal U) := by
    rw [← Ideal.comap_symm]
    ext z
    rw [Ideal.mem_comap, ← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
      PrimeSpectrum.mem_vanishingIdeal]
    simp only [I, Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
    constructor
    · intro H p hp
      obtain ⟨q, rfl⟩ : ∃ q, e.hom q = p := ⟨e.inv p, by simp⟩
      have hq : q ∈ ι ⁻¹' (S : Set X) := by
        rw [Set.mem_preimage, ← hφ, Scheme.Hom.comp_apply, hi]
        exact hp
      rw [hS] at hq
      have := H q (by
        rw [PrimeSpectrum.zeroLocus_span, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
        exact hq)
      rw [← hi]
      change e'.symm z ∈ Ideal.comap i.hom.hom q.asIdeal
      rw [Ideal.mem_comap]
      convert this
      exact e'.apply_symm_apply z
    · intro H q hq
      have hq' : q ∈ ι ⁻¹' (S : Set X) := by
        rw [hS]
        rw [PrimeSpectrum.zeroLocus_span, PrimeSpectrum.mem_zeroLocus,
          Set.singleton_subset_iff] at hq
        exact hq
      change ι q ∈ (S : Set X) at hq'
      rw [← hφ, Scheme.Hom.comp_apply] at hq'
      have := H _ hq'
      change e'.symm z ∈ Ideal.comap i.hom.hom q.asIdeal at this
      rw [Ideal.mem_comap] at this
      convert this
      exact (e'.apply_symm_apply z).symm
  let qe : Γ(X, U.1) ⧸ I.ideal U ≃+* N ⧸ (Ideal.span {g}).radical :=
    Ideal.quotientEquiv _ _ e' hmap
  let qi := qe.toCommRingCatIso
  refine ⟨Spec.map qi.hom ≫ I.subschemeCover.f U, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, Scheme.IdealSheafData.subschemeCover_map_subschemeι,
      Scheme.IdealSheafData.glueDataObjι, Category.assoc, IsAffineOpen.isoSpec_inv_ι,
      ← Category.assoc, ← Spec.map_comp, ← hφ, ← Category.assoc, ← Spec.map_comp]
    congr 2
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr
      (Spec.map qi.hom).surjective, Set.image_univ]
    rw [← Scheme.Hom.coe_opensRange, I.opensRange_subschemeCover_map U]
    rfl

end Boundary

section ChartG2

variable {U' : Scheme.{0}}

end ChartG2

section GenEtale

variable (e : ℕ)

end GenEtale

section FinalChart

variable {U' : Scheme.{0}}
  [IsIntegral U']

end FinalChart

end WeilConjectures.TraceFormula.Finiteness
end

end
