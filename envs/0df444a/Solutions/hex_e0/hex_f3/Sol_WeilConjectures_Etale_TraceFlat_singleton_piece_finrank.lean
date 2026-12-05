-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.singleton_piece_finrank
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:20.032134+00:00
-- url     : https://prove2.me/submissions/168469d0-43c3-4fed-aee3-fdde3099a6e4

import Mathlib
import Definitions.hex_b6.hex_f1.Def_WeilConjectures_Etale_TraceFlatLocalFactor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.singleton_piece_finrank`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace WeilConjectures.Etale.TraceFlat

variable {B : Type} [CommRing B] [IsArtinianRing B]

/-- The rank of an open singleton of a finite algebra is the point weight -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] [Algebra K B]
    [Module.Finite K B] {P : Scheme.{0}} (i : P ⟶ Spec (.of B)) [IsOpenImmersion i]
    (β : B →ₐ[K] K) (hi : Set.range i = {pointPrimeEquiv K B β}) :
    (i ≫ Spec.map (CommRingCat.ofHom (algebraMap K B))).finrank default = pointWeight β := by
  classical
  let p := pointPrimeEquiv K B β
  obtain ⟨r, hr, _, hother⟩ := IsArtinianRing.exists_not_mem_forall_mem_of_ne p.asIdeal
  have hother' (q : PrimeSpectrum B) (hq : q ≠ p) : r ∈ q.asIdeal :=
    hother q.asIdeal q.isPrime (fun h ↦ hq (PrimeSpectrum.ext h))
  let : IsLocalization.AtPrime (Localization.Away r) p.asIdeal :=
    away_isLocalization_atPrime p hr hother'
  let l := Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away r)))
  have hl : Set.range l = {p} := by
    change Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away r))) = {p}
    rw [PrimeSpectrum.localization_away_comap_range _ r]
    ext q
    exact ⟨fun h ↦ Set.mem_singleton_iff.mpr (by
      by_contra hn
      exact h (hother' q hn)), fun h ↦ by
        rw [Set.mem_singleton_iff.mp h]
        exact hr⟩
  let e := IsOpenImmersion.isoOfRangeEq i l (hi.trans hl.symm)
  let k := Spec.map (CommRingCat.ofHom (algebraMap K B))
  let k' := Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away r)))
  have hk : l ≫ k = k' := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq K B
      (Localization.Away r)).symm)
  have hf : Module.Finite K (Localization.Away r) := Module.Finite.of_surjective
    (Algebra.algHom K B (Localization.Away r)).toLinearMap
    (IsArtinianRing.localization_surjective (.powers r) _)
  have : IsFinite k' := (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 hf)
  have : Flat k' := Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
  have he : i ≫ k = e.hom ≫ k' :=
    (congrArg (fun g ↦ g ≫ k) (IsOpenImmersion.isoOfRangeEq_hom_fac i l _)).symm.trans
      ((Category.assoc _ _ _).trans (congrArg (fun g ↦ e.hom ≫ g) hk))
  change (i ≫ k).finrank default = _
  rw [he, Scheme.Hom.finrank_comp_left_of_isIso]
  have hrank : k'.finrank default = Module.finrank K (Localization.Away r) := by
    rw [Scheme.Hom.finrank_SpecMap_eq_finrank ((RingHom.finite_algebraMap).2 hf)
      (RingHom.flat_algebraMap_iff.2 inferInstance)]
    change (algebraMap K (Localization.Away r)).finrank _ = _
    rw [RingHom.finrank_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
    rfl
  exact hrank.trans (((IsLocalization.algEquiv p.asIdeal.primeCompl
    (Localization.Away r) (Localization.AtPrime p.asIdeal)).restrictScalars K).toLinearEquiv.finrank_eq)

end WeilConjectures.Etale.TraceFlat
end

end
