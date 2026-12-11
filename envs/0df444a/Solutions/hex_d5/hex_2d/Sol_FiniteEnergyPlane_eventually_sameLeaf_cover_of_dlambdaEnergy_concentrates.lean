-- Prove2me | solution 1 for FiniteEnergyPlane.eventually_sameLeaf_cover_of_dlambdaEnergy_concentrates
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T10:06:21.93879+00:00
-- url     : https://prove2.me/submissions/2bb0c6dc-268c-4476-96d1-db95c5aa3deb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_9f.hex_03.Thm_FiniteEnergyPlane_exists_subseq_tendstoCInftyLocWithin_near_boundary_point
import Theorems.hex_d1.hex_fd.Thm_FiniteEnergyPlane_exists_extension_local_boundary_puncture
import Theorems.hex_d0.hex_fe.Thm_FiniteEnergyPlane_eventually_sameLeaf_cover_of_tendsto_smooth_limit



namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem eventually_sameLeaf_cover_of_dlambdaEnergy_concentrates_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (t₀ γ : ℝ) (hγ : 0 < γ)
    (hbd : ∃ r > 0, ∀ Kc : Set ℂ, IsCompact Kc →
      Kc ⊆ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀} →
      ∃ M : ℝ, ∀ k, ∀ z ∈ Kc ∩ ball (0 : ℂ) 1, gradNorm H (u k) z ≤ M)
    (hconc : ∀ δ > 0, ∀ᶠ k in atTop,
      ENNReal.ofReal γ < dlambdaEnergy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) δ) (u k)) :
    ∀ δ > 0, ∀ᶠ k in atTop, ∃ θ : ℝ, ∀ s ∈ Icc (0 : ℝ) (1 - δ),
      ∃ t ∈ Ioo (t₀ - δ) (t₀ + δ), SameLeaf e (c k t) (ccwLoop 1 (θ + s)) := by
  intro δ hδ
  by_contra hfail
  rw [Filter.not_eventually] at hfail
  obtain ⟨ψ, hψ, hψP⟩ := Filter.extraction_of_frequently_atTop hfail
  obtain ⟨r, hr, hbdr⟩ := hbd
  obtain ⟨φ, hφ, v, hv, hv₀, hhol, hE, hb, hlim⟩ :=
    exists_subseq_tendstoCInftyLocWithin_near_boundary_point H hH J hJ P e z₀ he K hK hK₁ hK₀
      (fun k => u (ψ k)) (fun k => c (ψ k)) (fun k => hu (ψ k)) (fun k => hc (ψ k)) t₀ r hr
      (fun Kc hKc hsub => by
        obtain ⟨M, hM⟩ := hbdr Kc hKc hsub
        exact ⟨M, fun k z hz => hM (ψ k) z hz⟩)
  obtain ⟨ρ, hρe, hρell⟩ := he.1
  have hKρ : K ⊆ ball 0 ρ := fun z hz => by
    have h1 : ‖z‖ ≤ 1 := by simpa using hK₁ hz
    have : ‖z‖ < ρ := lt_of_le_of_lt h1 hρe.2.1
    simpa using this
  have hKV : ∀ z ∈ K, charField e z ≠ 0 := fun z hz h0 =>
    hK₀ (((hρell.2.1 z (hKρ hz)).1 h0) ▸ hz)
  obtain ⟨s, hs, hsr, w, hw, hwv⟩ :=
    exists_extension_local_boundary_puncture H hH J hJ e ρ hρe K hK hKρ hKV t₀ r hr v hv hv₀ hhol
      hE hb
  have hmono : StrictMono (fun k => ψ (φ k)) := hψ.comp hφ
  have key := eventually_sameLeaf_cover_of_tendsto_smooth_limit H hH J hJ P e z₀ he K hK hK₁ hK₀
    (fun k => u (ψ (φ k))) (fun k => c (ψ (φ k))) (fun k => hu (ψ (φ k)))
    (fun k => hc (ψ (φ k))) t₀ γ hγ
    (fun δ' hδ' => hmono.tendsto_atTop.eventually (hconc δ' hδ'))
    r hr v hv hv₀ hhol hE hb hlim s hs hsr w hw hwv δ hδ
  obtain ⟨k, hk⟩ := key.exists
  exact hψP (φ k) hk

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (t₀ γ : ℝ) (hγ : 0 < γ)
    (hbd : ∃ r > 0, ∀ Kc : Set ℂ, IsCompact Kc →
      Kc ⊆ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀} →
      ∃ M : ℝ, ∀ k, ∀ z ∈ Kc ∩ ball (0 : ℂ) 1, gradNorm H (u k) z ≤ M)
    (hconc : ∀ δ > 0, ∀ᶠ k in atTop,
      ENNReal.ofReal γ < dlambdaEnergy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) δ) (u k)) :
    ∀ δ > 0, ∀ᶠ k in atTop, ∃ θ : ℝ, ∀ s ∈ Icc (0 : ℝ) (1 - δ),
      ∃ t ∈ Ioo (t₀ - δ) (t₀ + δ), SameLeaf e (c k t) (ccwLoop 1 (θ + s)) :=
  eventually_sameLeaf_cover_of_dlambdaEnergy_concentrates_aux H hH J hJ P e z₀ he K hK hK₁ hK₀ u c hu hc t₀ γ hγ hbd hconc
