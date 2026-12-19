-- Prove2me | solution 1 for FiniteEnergyPlane.exists_isGraphChart_of_hasExpAsymptoticsEnd
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T07:15:39.230401+00:00
-- url     : https://prove2.me/submissions/f0d7dc30-9765-4b07-b448-7c114066115b

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Theorems.hex_2a.hex_ba.Thm_FiniteEnergyPlane_exists_normalFrame_of_hasExpAsymptoticsEnd
import Theorems.hex_97.hex_47.Thm_FiniteEnergyPlane_exists_isGraphChart_of_normalFrame



namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

theorem exists_isGraphChart_of_hasExpAsymptoticsEnd_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J : V 1 → V 1 →L[ℝ] V 1)
    (hJ : IsCompatibleXiStructure H J) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H J e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hend₀ : ∀ w ∈ Γ₀, ∃ (Q : ReebOrbit H) (b : ℝ), 0 < b ∧
      HasExpAsymptoticsEnd H u₀ (cylEndAt w) Q (-1) b) :
    ∃ (c : ℝ) (Φ : ℂ × ℂ → V 1), IsGraphChart H e ρ Γ₀ u₀ c Φ := by
  obtain ⟨N, c, v, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_normalFrame_of_hasExpAsymptoticsEnd H hH e ρ he z₀ hz₀ J hJ Γ₀ u₀ hΓ₀ hu₀ hemb₀.2 hend₀
  exact exists_isGraphChart_of_normalFrame H hH e he.1 ρ Γ₀ hu₀.1 u₀ hu₀.2.1 hu₀.2.2.1 N h1 h2 c v
    h3 h4 h5 h6 h7 h8

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J : V 1 → V 1 →L[ℝ] V 1)
    (hJ : IsCompatibleXiStructure H J) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H J e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hend₀ : ∀ w ∈ Γ₀, ∃ (Q : ReebOrbit H) (b : ℝ), 0 < b ∧
      HasExpAsymptoticsEnd H u₀ (cylEndAt w) Q (-1) b) :
    ∃ (c : ℝ) (Φ : ℂ × ℂ → V 1), IsGraphChart H e ρ Γ₀ u₀ c Φ :=
  exists_isGraphChart_of_hasExpAsymptoticsEnd_aux H hH e ρ he z₀ hz₀ J hJ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hend₀
