-- Prove2me | solution 1 for FiniteEnergyPlane.exists_bound_iteratedFDerivWithin_halfPlane_of_gradNorm_le
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T19:15:19.402169+00:00
-- url     : https://prove2.me/submissions/d34b1782-7423-4d82-a96d-fcab36d3aea2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_e5.hex_1a.Thm_FiniteEnergyPlane_exists_bound_iteratedFDerivWithin_ball_of_gradNorm_le
import Theorems.hex_25.hex_7c.Thm_FiniteEnergyPlane_exists_subseq_bound_iteratedFDerivWithin_halfBall_of_gradNorm_le



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem bpbn_main (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ ‖z‖ < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ e '' K)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2) :
    ∀ Q ⊆ {z : ℂ | 0 ≤ z.im}, IsCompact Q → ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ Q,
      ‖iteratedFDerivWithin ℝ m (v k) {z : ℂ | 0 ≤ z.im} z‖ ≤ M := by
  intro Q hQ hQc m
  by_contra hcon
  push_neg at hcon
  have hfr : ∀ n : ℕ, ∃ᶠ k in atTop, ∃ z ∈ Q,
      (n : ℝ) < ‖iteratedFDerivWithin ℝ m (v k) {z : ℂ | 0 ≤ z.im} z‖ := by
    intro n
    refine (hcon n).mono fun k hk => ?_
    simpa using hk
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_forall_of_frequently hfr
  choose z hzQ hz using hφP
  obtain ⟨zs, hzsQ, ψ₁, hψ₁, hlim⟩ := hQc.tendsto_subseq hzQ
  have hφψ : StrictMono (φ ∘ ψ₁) := hφ.comp hψ₁
  -- the final contradiction, given a bound near zs along a further subsequence
  have key : ∀ (ψ₂ : ℕ → ℕ), StrictMono ψ₂ → ∀ δ > 0, ∀ M : ℝ,
      (∀ᶠ j in atTop, ∀ w : ℂ, 0 ≤ w.im → ‖w - zs‖ < δ →
        ‖iteratedFDerivWithin ℝ m (v (φ (ψ₁ (ψ₂ j)))) {z : ℂ | 0 ≤ z.im} w‖ ≤ M) → False := by
    intro ψ₂ hψ₂ δ hδ M hM
    have hlim2 : Tendsto (fun j => z (ψ₁ (ψ₂ j))) atTop (𝓝 zs) :=
      hlim.comp hψ₂.tendsto_atTop
    have hnear : ∀ᶠ j in atTop, ‖z (ψ₁ (ψ₂ j)) - zs‖ < δ := by
      have := (Metric.tendsto_nhds.1 hlim2) δ hδ
      simpa [dist_eq_norm] using this
    have hbig : ∀ᶠ j : ℕ in atTop, M < (j : ℝ) := by
      obtain ⟨N, hN⟩ := exists_nat_gt M
      filter_upwards [eventually_ge_atTop N] with j hj
      exact hN.trans_le (by exact_mod_cast hj)
    obtain ⟨j, hj1, hj2, hj3⟩ := (hM.and (hnear.and hbig)).exists
    have hle : (j : ℝ) ≤ (ψ₁ (ψ₂ j) : ℝ) := by
      exact_mod_cast (hψ₂.id_le j).trans (hψ₁.id_le _)
    have h1 := hj1 _ (hQ (hzQ _)) hj2
    have h2 := hz (ψ₁ (ψ₂ j))
    linarith
  rcases (show (0 : ℝ) ≤ zs.im from hQ hzsQ).lt_or_eq with hpos | hzero
  · obtain ⟨δ, hδ, hbd⟩ := exists_bound_iteratedFDerivWithin_ball_of_gradNorm_le H hH J hJ v R hR
      hv hv₀ hhol (fun k x hx => by
        obtain ⟨w, hw, hwx⟩ := hb k x hx
        rw [← hwx]
        exact he.2.2.1 (hKρ hw)) hgrad zs hpos
    obtain ⟨M, hM⟩ := hbd m
    refine key id strictMono_id δ hδ M ?_
    filter_upwards [hφψ.tendsto_atTop.eventually hM] with j hj w _ hw
    exact hj w (by simpa [dist_eq_norm] using hw)
  · set x₀ : ℝ := zs.re
    have hzs : zs = (x₀ : ℂ) := Complex.ext (by simp [x₀]) (by simp [← hzero])
    have hRφ : Tendsto (fun j => R ((φ ∘ ψ₁) j)) atTop atTop := hR.comp hφψ.tendsto_atTop
    obtain ⟨ψ₂, hψ₂, δ, hδ, hbd⟩ := exists_subseq_bound_iteratedFDerivWithin_halfBall_of_gradNorm_le
      H hH J hJ e ρ he K hK hKρ hK₀ (fun j => v ((φ ∘ ψ₁) j)) (fun j => R ((φ ∘ ψ₁) j)) hRφ
      (fun j => hv _) (fun j => hv₀ _) (fun j => hhol _) (fun j => hb _) (fun j => hgrad _) x₀
    obtain ⟨M, hM⟩ := hbd m
    refine key ψ₂ hψ₂ δ hδ M ?_
    filter_upwards [hM] with j hj w hw0 hw
    rw [hzs] at hw
    exact hj w hw0 hw

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ ‖z‖ < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ e '' K)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2) :
    ∀ Q ⊆ {z : ℂ | 0 ≤ z.im}, IsCompact Q → ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ Q,
      ‖iteratedFDerivWithin ℝ m (v k) {z : ℂ | 0 ≤ z.im} z‖ ≤ M :=
  bpbn_main H hH J hJ e ρ he K hK hKρ hK₀ v R hR hv hv₀ hhol hb hgrad
