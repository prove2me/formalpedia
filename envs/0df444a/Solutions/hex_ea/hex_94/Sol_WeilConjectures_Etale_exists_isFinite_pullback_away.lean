-- Prove2me | solution 1 for WeilConjectures.Etale.exists_isFinite_pullback_away
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:04.559195+00:00
-- url     : https://prove2.me/submissions/2bff7814-7ade-4711-b0d1-7702f17118f4

import Mathlib
import Definitions.hex_6f.hex_9c.Def_WeilConjectures_Etale_EtaleGenericFinitenessSchemes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_isFinite_pullback_away`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

/-- An étale separated quasi-compact morphism is finite over a neighbourhood of a generic point -/
theorem _root_.solution {R : CommRingCat.{u}} [IsNoetherianRing R] (p : Ideal R)
    [p.IsPrime] (hp : p ∈ minimalPrimes R) {U : Scheme.{u}} (f : U ⟶ Spec R) [Etale f]
    [IsSeparated f] [QuasiCompact f] :
    ∃ s ∉ p, IsFinite (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s))))) := by
  classical
  have : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace f
  let 𝒰 := U.affineOpenCover
  obtain ⟨F, hF⟩ : ∃ F : Finset 𝒰.I₀, ∀ x, ∃ i ∈ F, x ∈ Set.range (𝒰.f i) := by
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ Set.range (𝒰.f i))
      (fun i ↦ (𝒰.f i).isOpenEmbedding.isOpen_range)
      (fun x _ ↦ Set.mem_iUnion.2 ⟨𝒰.idx x, 𝒰.covers x⟩)
    exact ⟨F, fun x ↦ by simpa using hF (Set.mem_univ x)⟩
  have key : ∀ i, ∃ φ : R ⟶ 𝒰.X i, Spec.map φ = 𝒰.f i ≫ f := fun i ↦ Spec.map_surjective _
  choose φ hφ using key
  have het : ∀ i, (φ i).hom.Etale := fun i ↦ by
    rw [← HasRingHomProperty.Spec_iff (P := @Etale), hφ]; infer_instance
  choose s hsp hs using fun i ↦ exists_isFinite_pullback_away_Spec p hp (φ i) (het i)
  let t := ∏ i ∈ F, s i
  have htp : t ∉ p := by
    intro hmem
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := ‹p.IsPrime›)).1 hmem
    exact hsp i hi
  refine ⟨t, htp, ?_⟩
  let ψ := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away t)))
  have hfin : ∀ i ∈ F, IsFinite (pullback.snd (𝒰.f i ≫ f) ψ) := by
    intro i hi
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s hi
    have ht : t = c * s i := by rw [mul_comm]; exact hc
    have := hs i c
    rw [← ht, hφ i] at this
    exact this
  have : LocallyQuasiFinite (pullback.snd f ψ) := locallyQuasiFinite_of_etale _
  have : UniversallyClosed (pullback.snd f ψ) := by
    refine universallyClosed_of_jointly_surjective (pullback.snd f ψ) (ι := F)
      (fun i ↦ pullback.snd (𝒰.f i.1) (pullback.fst f ψ)) ?_ ?_
    · intro y
      obtain ⟨i, hi, hy⟩ := hF (pullback.fst f ψ y)
      exact ⟨⟨i, hi⟩, by rw [Scheme.Pullback.range_snd]; exact hy⟩
    · intro i
      rw [← pullbackRightPullbackFstIso_hom_snd]
      have := hfin i.1 i.2
      infer_instance
  have : IsProper (pullback.snd f ψ) := ⟨⟩
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end WeilConjectures.Etale
end

end
