-- Prove2me | solution 1 for FiniteEnergyPlane.exists_spanningDisk_embeddedHoloDisk_near_elliptic
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T20:57:55.610534+00:00
-- url     : https://prove2.me/submissions/b9482271-4001-4bed-987a-4411f4fa105c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_57.hex_8b.Thm_FiniteEnergyPlane_exists_spanningDisk_charField_eq_smul_near_elliptic
import Theorems.hex_8b.hex_53.Thm_FiniteEnergyPlane_exists_embeddedHoloDisk_of_charField_eq_smul



/-! Sketch of the existence child of Hryniewicz (2014) Lemma 3.5 over the normal-form child and the
Bishop-disk child. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem exists_spanningDisk_embeddedHoloDisk_near_elliptic_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (C : ℝ) (hC : diskArea e < ENNReal.ofReal C) (U : Set ℂ) (hU : U ∈ 𝓝 z₀) :
    ∃ e' : ℂ → V 1, IsSpecialSpanningDisk H P e' z₀ ∧ e' z₀ = e z₀ ∧ (∀ z ∉ U, e' z = e z) ∧
      diskArea e' < ENNReal.ofReal C ∧
      ∃ J₀ : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J₀ ∧
        ∃ u₀ : ℂ → V 1, IsEmbeddedHoloDisk H J₀ e' z₀ (ball 0 1) u₀ ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u₀ z) ∉ Set.range P.x := by
  obtain ⟨e', he', h0, hoff, hC', φ, c, r, hc, hr, hφ, hφ0, hφi, hφm, hφd, hchar⟩ :=
    exists_spanningDisk_charField_eq_smul_near_elliptic H hH P e z₀ he C hC U hU
  obtain ⟨ρ, hρ, -⟩ := he'.1
  have hsph := he'.2.1
  obtain ⟨J₀, hJ₀, u₀, hu₀, hin⟩ :=
    exists_embeddedHoloDisk_of_charField_eq_smul H hH e' ρ hρ φ c r hc hr hφ hφi hφm hφd hchar
  rw [hφ0] at hu₀
  refine ⟨e', he', h0, hoff, hC', J₀, hJ₀, u₀, hu₀, fun z hz hmem => ?_⟩
  obtain ⟨y, hy, hyeq⟩ := hin z hz
  rw [← hsph] at hmem
  obtain ⟨y', hy', hy'eq⟩ := hmem
  have hρ1 : 1 < ρ := hρ.2.1
  have hyρ : y ∈ ball (0 : ℂ) ρ := ball_subset_ball hρ1.le hy
  have hy'ρ : y' ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff]; rw [mem_sphere_zero_iff_norm] at hy'; linarith
  have := hρ.2.2.2.1 hy'ρ hyρ (hy'eq.trans hyeq.symm)
  rw [mem_ball_zero_iff] at hy
  rw [mem_sphere_zero_iff_norm] at hy'
  rw [this] at hy'
  linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (C : ℝ) (hC : diskArea e < ENNReal.ofReal C) (U : Set ℂ) (hU : U ∈ 𝓝 z₀) :
    ∃ e' : ℂ → V 1, IsSpecialSpanningDisk H P e' z₀ ∧ e' z₀ = e z₀ ∧ (∀ z ∉ U, e' z = e z) ∧
      diskArea e' < ENNReal.ofReal C ∧
      ∃ J₀ : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J₀ ∧
        ∃ u₀ : ℂ → V 1, IsEmbeddedHoloDisk H J₀ e' z₀ (ball 0 1) u₀ ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u₀ z) ∉ Set.range P.x :=
  exists_spanningDisk_embeddedHoloDisk_near_elliptic_aux H hH P e z₀ he C hC U hU
