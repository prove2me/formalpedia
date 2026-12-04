-- Prove2me | solution 1 for FiniteEnergyPlane.exists_eLpNorm_fderiv_fderiv_halfDisk_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T12:21:16.314806+00:00
-- url     : https://prove2.me/submissions/4c7858cc-2021-465c-8be6-b1834c964285

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_6c.hex_ac.Thm_FiniteEnergyPlane_exists_eLpNorm_fderiv_fderiv_halfBall_le_of_tendsto
import Theorems.hex_5e.hex_2e.Thm_FiniteEnergyPlane_exists_eLpNorm_restrict_halfDisk_le_of_halfBall_le
import Theorems.hex_d6.hex_68.Thm_JHolomorphic_exists_eLpNorm_fderiv_fderiv_le
import Mathlib.Analysis.Calculus.FDeriv.Measurable



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem halfDisk_assemble_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (u : ℕ → ℂ → E) (q : ℝ≥0∞) (hq : 1 ≤ q) (r rr : ℝ) (hrr : 0 < rr) (N : ℕ) (Cl : ℝ)
    (Ci : ℝ≥0)
    (hloc : ∀ ν, N ≤ ν → ∀ x₀ : ℝ, |x₀| ≤ r → eLpNorm (fderiv ℝ (fderiv ℝ (u ν))) q
      (volume.restrict (ball (x₀ : ℂ) (rr / 2) ∩ {z : ℂ | 0 < z.im})) ≤ ENNReal.ofReal Cl)
    (hint : ∀ ν, N ≤ ν → eLpNorm (fderiv ℝ (fderiv ℝ (u ν))) q
      (volume.restrict {z : ℂ | ‖z‖ ≤ r ∧ rr / 4 ≤ z.im}) ≤ Ci) :
    ∃ C : ℝ≥0, ∀ ν, N ≤ ν → eLpNorm (fderiv ℝ (fderiv ℝ (u ν))) q
      (volume.restrict {z : ℂ | ‖z‖ < r ∧ 0 < z.im}) ≤ C :=
  exists_eLpNorm_restrict_halfDisk_le_of_halfBall_le
    (fun ν => fderiv ℝ (fderiv ℝ (u ν)))
    (fun ν => (measurable_fderiv ℝ (fderiv ℝ (u ν))).aestronglyMeasurable) hq r rr hrr N
    (ENNReal.ofReal Cl) Ci hloc hint ENNReal.ofReal_ne_top

theorem exists_eLpNorm_fderiv_fderiv_halfDisk_le_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p) (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (ρ : ℝ) (u : ℕ → ℂ → E) (N₀ : ℕ) :
    let D : Set ℂ := {z | ‖z‖ < ρ ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < ρ ∧ 0 < z.im}
    (∀ ν ≥ N₀, ContDiffOn ℝ ∞ (u ν) D) →
    (∀ ν ≥ N₀, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν ≥ N₀, Set.MapsTo (u ν) D K₀) → (∀ ν ≥ N₀, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) →
    (∃ C : ℝ≥0, ∀ ν ≥ N₀,
      eLpNorm (fderiv ℝ (u ν)) (ENNReal.ofReal p) (volume.restrict D₀) ≤ C) →
    ∀ r < ρ, ∃ N : ℕ, ∃ C : ℝ≥0, ∀ ν ≥ N,
      eLpNorm (fderiv ℝ (fderiv ℝ (u ν))) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | ‖z‖ < r ∧ 0 < z.im}) ≤ C := by
  intro D D₀ hu hhol hmaps huL hbd r hrρ
  obtain ⟨N₁, rr, hrr, Cl, hloc⟩ := exists_eLpNorm_fderiv_fderiv_halfBall_le_of_tendsto p hp J Jν O
    K₀ hJ hJν hconv L hL hK₀ hK₀O ρ u N₀ hu hhol hmaps huL hbd r hrρ
  obtain ⟨M₀, hM₀⟩ := hbd
  have hp1 : 1 < p := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  have hD₀open : IsOpen D₀ :=
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hD₀D : D₀ ⊆ D := fun z hz => ⟨hz.1, hz.2.le⟩
  -- the interior part
  set Ki : Set ℂ := {z : ℂ | ‖z‖ ≤ r ∧ rr / 4 ≤ z.im} with hKidef
  have hKic : IsCompact Ki := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_im)) ?_
    exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := r)).subset fun z hz => by
      rw [mem_closedBall, dist_zero_right]; exact hz.1
  have hKiD : Ki ⊆ D₀ := fun z hz => ⟨lt_of_le_of_lt hz.1 hrρ, by linarith [hz.2]⟩
  have hconv' : JHolomorphic.TendstoCInftyLocOn (fun ν => Jν (ν + N₀)) J O := by
    intro K hKO hK m
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact (tendsto_add_atTop_nat N₀).eventually
      (Metric.tendstoUniformlyOn_iff.1 (hconv K hKO hK m) ε hε)
  obtain ⟨Ci, hCi⟩ := JHolomorphic.exists_eLpNorm_fderiv_fderiv_le p hp J (fun ν => Jν (ν + N₀))
    O K₀ hJ (fun ν => hJν _) hconv' hK₀ hK₀O D₀ hD₀open (fun ν => u (ν + N₀))
    (fun ν => (hu _ (by omega)).mono hD₀D) (fun ν => hhol _ (by omega))
    (fun ν => (hmaps _ (by omega)).mono_left hD₀D)
    (fun K hKU _ => ⟨M₀, fun ν =>
      (eLpNorm_mono_measure _ (Measure.restrict_mono hKU le_rfl)).trans (hM₀ _ (by omega))⟩)
    Ki hKiD hKic
  have hint : ∀ ν, max N₁ N₀ ≤ ν → eLpNorm (fderiv ℝ (fderiv ℝ (u ν))) (ENNReal.ofReal p)
      (volume.restrict Ki) ≤ Ci := by
    intro ν hν
    have := hCi (ν - N₀)
    simp only [Nat.sub_add_cancel ((le_max_right _ _).trans hν)] at this
    exact this
  obtain ⟨C, hC⟩ := halfDisk_assemble_fderiv u (ENNReal.ofReal p) hq1 r rr hrr (max N₁ N₀) Cl Ci
    (fun ν hν => hloc ν ((le_max_left _ _).trans hν)) hint
  exact ⟨max N₁ N₀, C, fun ν hν => hC ν hν⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p) (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (ρ : ℝ) (u : ℕ → ℂ → E) (N₀ : ℕ) :
    let D : Set ℂ := {z | ‖z‖ < ρ ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < ρ ∧ 0 < z.im}
    (∀ ν ≥ N₀, ContDiffOn ℝ ∞ (u ν) D) →
    (∀ ν ≥ N₀, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν ≥ N₀, Set.MapsTo (u ν) D K₀) → (∀ ν ≥ N₀, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) →
    (∃ C : ℝ≥0, ∀ ν ≥ N₀,
      eLpNorm (fderiv ℝ (u ν)) (ENNReal.ofReal p) (volume.restrict D₀) ≤ C) →
    ∀ r < ρ, ∃ N : ℕ, ∃ C : ℝ≥0, ∀ ν ≥ N,
      eLpNorm (fderiv ℝ (fderiv ℝ (u ν))) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | ‖z‖ < r ∧ 0 < z.im}) ≤ C :=
  exists_eLpNorm_fderiv_fderiv_halfDisk_le_aux p hp J Jν O K₀ hJ hJν hconv L hL hK₀ hK₀O ρ u N₀
