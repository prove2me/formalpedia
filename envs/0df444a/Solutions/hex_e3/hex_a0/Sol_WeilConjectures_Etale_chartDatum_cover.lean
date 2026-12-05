-- Prove2me | solution 1 for WeilConjectures.Etale.chartDatum_cover
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T13:04:34.563258+00:00
-- url     : https://prove2.me/submissions/f0665b1a-e615-487d-9dea-db6dc37b1547

import Mathlib
import Definitions.hex_29.hex_6f.Def_WeilConjectures_Etale_ChartDatum_RecOn
import Theorems.hex_ab.hex_e6.Thm_AlgebraicGeometry_smooth_affine_chart_with_star
import Theorems.hex_68.hex_6c.Thm_WeilConjectures_Etale_exists_away_finiteModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartDatum_cover`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- Open subsets with chart data cover a smooth scheme -/
theorem _root_.solution (K : Type) [Field K] (d : ℕ) {U P : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Spec (.of K))
    [SmoothOfRelativeDimension d (j ≫ p)] (x : U) :
    ∃ (W : Scheme.{0}) (ι : W ⟶ U), IsOpenImmersion ι ∧ Nonempty (ChartDatum K d j p ι) ∧
      x ∈ Set.range ι.base := by
  classical
  obtain ⟨V, hV, a, hxV, ha, hfac, -⟩ := smooth_affine_chart_with_star (j ≫ p) d x
  have : LocallyQuasiFinite a := WeilConjectures.Etale.locallyQuasiFinite_of_etale a
  let B : Type := Γ(U, V)
  let φ : CommRingCat.of (MvPolynomial (Fin d) K) ⟶ Γ(U, V) := Spec.preimage a
  have hφ : Spec.map φ = a := Spec.map_preimage a
  letI : Algebra K B := (φ.hom.comp (algebraMap K (MvPolynomial (Fin d) K))).toAlgebra
  let h : MvPolynomial (Fin d) K →ₐ[K] B := { φ.hom with commutes' := fun _ => rfl }
  have eh : Spec.map (CommRingCat.ofHom h.toRingHom) = a := hφ
  have hgood : ChartGood h := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [eh] <;> infer_instance
  have hft : φ.hom.FiniteType := by
    have : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
    exact HasRingHomProperty.Spec_iff.mp this
  have : Algebra.FiniteType K B :=
    RingHom.FiniteType.comp hft (RingHom.FiniteType.of_finitePresentation
      (RingHom.finitePresentation_algebraMap.mpr inferInstance))
  let q : PrimeSpectrum B := hV.primeIdealOf ⟨x, hxV⟩
  obtain ⟨s, hs, m, hmf, hmp⟩ := exists_away_finiteModel K h hgood q
  let B' := Localization.Away s
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have : IsNoetherianRing B' := inferInstance
  let ιl : Spec (CommRingCat.of B') ⟶ Spec Γ(U, V) := Spec.map (CommRingCat.ofHom (algebraMap B B'))
  have : IsOpenImmersion ιl := IsOpenImmersion.of_isLocalization s
  let ι : Spec (CommRingCat.of B') ⟶ U := ιl ≫ hV.fromSpec
  have eu : Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp h).toRingHom) = ιl ≫ a := by
    rw [← hφ, ← Spec.map_comp]; rfl
  have : Flat (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp h).toRingHom)) := by
    rw [eu]; infer_instance
  have : LocallyOfFinitePresentation
      (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp h).toRingHom)) := by
    rw [eu]; infer_instance
  have : LocallyQuasiFinite
      (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp h).toRingHom)) := by
    rw [eu]; infer_instance
  refine ⟨Spec (CommRingCat.of B'), ι, inferInstance, ⟨{
    u := Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp h).toRingHom)
    hu := by rw [eu, Category.assoc, hfac, Category.assoc]
    a := m
    fin := hmf
    ha := hmp
    noeth := (inferInstance : TopologicalSpace.NoetherianSpace (PrimeSpectrum B')) }⟩, ?_⟩

  have hq : q ∈ Set.range (PrimeSpectrum.comap (algebraMap B B')) := by
    rw [PrimeSpectrum.localization_away_comap_range B' s]; exact hs
  obtain ⟨y, hy⟩ := hq
  refine ⟨y, ?_⟩
  change hV.fromSpec.base (ιl.base y) = x
  have : ιl.base y = q := hy
  rw [this]
  exact hV.fromSpec_primeIdealOf ⟨x, hxV⟩

end WeilConjectures.Etale
end

end
