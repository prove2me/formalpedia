-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.exists_finite_smooth_normalization_of_integral_proper_curve_with_smooth_fibres
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:33:06.917931+00:00
-- url     : https://prove2.me/submissions/e571cda8-d0b5-459b-b9c9-2b47081fe37c

import Mathlib
import Theorems.hex_60.hex_20.Thm_WeilConjectures_Etale_CurveCd_isFinite_fromNormalization
import Theorems.hex_53.hex_c8.Thm_WeilConjectures_Etale_CurveCd_isIso_pullback_snd_nu
import Theorems.hex_f1.hex_47.Thm_WeilConjectures_Etale_CurveCd_smoothOfRelativeDimension_of_smooth
import Theorems.hex_e9.hex_4a.Thm_WeilConjectures_Etale_CurveCd_smooth_nu
import Theorems.hex_7d.hex_76.Thm_WeilConjectures_Etale_CurveCd_topologicalKrullDim_nu_le
import Theorems.hex_fd.hex_a5.Thm_WeilConjectures_Etale_RfShriek_topologicalKrullDim_closure_le

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.exists_finite_smooth_normalization_of_integral_proper_curve_with_smooth_fibres`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open WeilConjectures.Etale
open WeilConjectures.Etale.CurveCd (isFinite_fromNormalization smooth_nu topologicalKrullDim_nu_le smoothOfRelativeDimension_of_smooth)
open WeilConjectures.Etale.RfShriek (topologicalKrullDim_closure_le)

namespace WeilConjectures.CurveTrace.Nonreduced

/-- The normalization of an integral proper curve, with surjectivity and trivial fibres over the smooth locus -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {Y : Scheme.{0}} [IsIntegral Y]
    (c : Y ⟶ Spec (.of k)) [IsProper c] (hdim : topologicalKrullDim Y = 1) :
    ∃ (N : Scheme.{0}) (v : N ⟶ Y) (_ : IsIntegral N),
      IsFinite v ∧ IsProper (v ≫ c) ∧ SmoothOfRelativeDimension 1 (v ≫ c) ∧
      v (genericPoint N) = genericPoint Y ∧ IsIso (v.residueFieldMap (genericPoint N))
      ∧ Function.Surjective v
      ∧ (∀ (Ω : Type) [Field Ω] (s : Spec (.of Ω) ⟶ Y),
        s default ∈ c.smoothLocus → Subsingleton (FibPt v s)) := by
  let W := c.smoothLocus.toScheme
  let j : W ⟶ Y := c.smoothLocus.ι
  let N := j.normalization
  let i : W ⟶ N := j.toNormalization
  let v : N ⟶ Y := j.fromNormalization
  have hj : DenseRange j := by
    change Dense (Set.range c.smoothLocus.ι)
    rw [Scheme.Opens.range_ι]
    exact c.dense_smoothLocus_of_perfectField
  have : Nonempty W := (c.dense_smoothLocus_of_perfectField.nonempty).to_subtype
  have : IsIntegral W := isIntegral_of_isOpenImmersion j
  have : QuasiCompact j := inferInstanceAs (QuasiCompact c.smoothLocus.ι)
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion j.toNormalization)
  have : IsReduced N := inferInstanceAs (IsReduced j.normalization)
  have hiDense : DenseRange i := j.toNormalization.denseRange
  have hirr : IsIrreducible (Set.range i) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ W).image i i.continuous.continuousOn
  have : IrreducibleSpace N := by
    apply (irreducibleSpace_def N).mpr
    change IsIrreducible (Set.univ : Set N)
    rw [← hiDense.closure_range]
    exact hirr.closure
  have : IsIntegral N := isIntegral_of_irreducibleSpace_of_isReduced N
  have : IsFinite v := isFinite_fromNormalization k c j
  have : IsProper (v ≫ c) := inferInstance
  have : Smooth (v ≫ c) := smooth_nu c hdim.le
  have hW : topologicalKrullDim Y ≤ topologicalKrullDim W := by
    have h := topologicalKrullDim_closure_le j c
    rw [hj.closure_range, (Homeomorph.Set.univ Y).isHomeomorph.topologicalKrullDim_eq] at h
    exact h
  have hNle : topologicalKrullDim N ≤ topologicalKrullDim Y := topologicalKrullDim_nu_le c
  have hNge : topologicalKrullDim Y ≤ topologicalKrullDim N :=
    hW.trans i.isOpenEmbedding.isInducing.topologicalKrullDim_le
  have hdN : topologicalKrullDim N = 1 := (le_antisymm hNle hNge).trans hdim
  have hsmooth := smoothOfRelativeDimension_of_smooth (v ≫ c) 1 hdN
  have hcomp : i ≫ v = j := j.toNormalization_fromNormalization
  have hgen : i (genericPoint W) = genericPoint N := genericPoint_eq_of_isOpenImmersion i
  have hvgen : v (genericPoint N) = genericPoint Y := by
    rw [← hgen, ← Scheme.Hom.comp_apply, hcomp]
    exact genericPoint_eq_of_isOpenImmersion j
  have hres : IsIso (v.residueFieldMap (genericPoint N)) := by
    rw [← hgen]
    have hiso : IsIso ((i ≫ v).residueFieldMap (genericPoint W)) := by
      exact hcomp.symm ▸ inferInstanceAs (IsIso (j.residueFieldMap (genericPoint W)))
    letI : IsIso (v.residueFieldMap (i (genericPoint W)) ≫ i.residueFieldMap (genericPoint W)) := by
      rw [← Scheme.residueFieldMap_comp]
      exact hiso
    exact IsIso.of_isIso_comp_right _ (i.residueFieldMap (genericPoint W))
  have hSurj : Function.Surjective v := by
    have hsub : Set.range j ⊆ Set.range v := by
      rintro _ ⟨w, rfl⟩
      exact ⟨i w, by rw [← Scheme.Hom.comp_apply, hcomp]⟩
    intro y
    exact closure_minimal hsub v.isClosedMap.isClosed_range (hj y)
  have hsingle (Ω : Type) [Field Ω] (s : Spec (.of Ω) ⟶ Y)
      (hs : s default ∈ c.smoothLocus) : Subsingleton (FibPt v s) := by
    have hs' : Set.range s ⊆ Set.range j := by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z default]
      change s default ∈ Set.range c.smoothLocus.ι
      rw [Scheme.Opens.range_ι]
      exact hs
    let s' := IsOpenImmersion.lift j s hs'
    have hsComp : s' ≫ j = s := IsOpenImmersion.lift_fac _ _ _
    have : IsIso (pullback.snd v j) :=
      WeilConjectures.Etale.CurveCd.isIso_pullback_snd_nu c j (by
        change Set.range c.smoothLocus.ι ⊆ _
        rw [Scheme.Opens.range_ι])
    refine ⟨fun a b => Subtype.ext ?_⟩
    let tA := pullback.lift a.val s' (a.property.trans hsComp.symm)
    let tB := pullback.lift b.val s' (b.property.trans hsComp.symm)
    have h : tA = tB := (cancel_mono (pullback.snd v j)).mp (by
      dsimp only [tA, tB]
      rw [pullback.lift_snd, pullback.lift_snd])
    have hf := congrArg (fun t => t ≫ pullback.fst v j) h
    simpa only [tA, tB, pullback.lift_fst] using hf
  exact ⟨N, v, ‹_›, ‹_›, ‹_›, hsmooth, hvgen, hres, hSurj, hsingle⟩

end WeilConjectures.CurveTrace.Nonreduced
end

end
