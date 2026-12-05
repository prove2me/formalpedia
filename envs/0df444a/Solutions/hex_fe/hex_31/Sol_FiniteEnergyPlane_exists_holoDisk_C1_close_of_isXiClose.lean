-- Prove2me | solution 1 for FiniteEnergyPlane.exists_holoDisk_C1_close_of_isXiClose
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T10:05:48.227915+00:00
-- url     : https://prove2.me/submissions/447931e5-b836-4e31-8dad-b40fe32eb88a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_86.hex_59.Thm_FiniteEnergyPlane_exists_deriv_dbarJ_eq_of_isEmbeddedHoloDisk
import Theorems.hex_2b.hex_e4.Thm_FiniteEnergyPlane_exists_holoDisk_C1_close_of_linearization_onto



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem exists_holoDisk_C1_close_of_isXiClose_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
        ∃ (u : ℂ → V 1) (c : ℝ → ℂ), ContDiffOn ℝ ∞ u (closedBall 0 1) ∧
          JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u ∧ Continuous c ∧
          (∀ t, c t ∈ ball (0 : ℂ) 1 ∧ u (ccwLoop 1 t) = e (c t) ∧ ‖c t - c₀ t‖ ≤ δ) ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z - u₀ z‖ ≤ δ ∧
            ‖fderivWithin ℝ u (closedBall 0 1) z - fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤ δ :=
  exists_holoDisk_C1_close_of_linearization_onto H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀
    (fun f hf => exists_deriv_dbarJ_eq_of_isEmbeddedHoloDisk H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ f hf)
    δ hδ

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
        ∃ (u : ℂ → V 1) (c : ℝ → ℂ), ContDiffOn ℝ ∞ u (closedBall 0 1) ∧
          JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u ∧ Continuous c ∧
          (∀ t, c t ∈ ball (0 : ℂ) 1 ∧ u (ccwLoop 1 t) = e (c t) ∧ ‖c t - c₀ t‖ ≤ δ) ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z - u₀ z‖ ≤ δ ∧
            ‖fderivWithin ℝ u (closedBall 0 1) z - fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤ δ :=
  exists_holoDisk_C1_close_of_isXiClose_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ δ hδ
