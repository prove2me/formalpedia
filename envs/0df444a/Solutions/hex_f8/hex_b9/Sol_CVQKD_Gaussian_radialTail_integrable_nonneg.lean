-- Prove2me | solution 1 for CVQKD.Gaussian.radialTail_integrable_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:05.57735+00:00
-- url     : https://prove2.me/submissions/583dffe7-3d4e-4f5b-a18e-430e0e68968a

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_4b.hex_5f.Def_CVQKD_Gaussian_SectorEnvelope
import Theorems.hex_04.hex_48.Thm_CVQKD_Gaussian_radialSectorDensity_bounds

noncomputable section

section
/-! # The p=q=2 scalar radial-tail theorem

The integrand is the literal degree probability times the radial density in
Section 3 of the manuscript. Integrability, singular endpoint cancellation,
finite-sum integration, the union bound and exact beta normalization are proved.
The result includes the literal half-open omitted domain and the exact original
prefactor. No coherent-state resolution or operator theorem is assumed here.
-/

open MeasureTheory Set Filter
open scoped BigOperators
namespace CVQKD.Gaussian

private theorem integrableOn_majorant {n k : ℕ} {s : Set (ℝ × ℝ)}
    (hs : s ⊆ unitSquare) : IntegrableOn (radialMajorant n k) s (volume.prod volume) := by
  apply (continuous_radialMajorant n k).integrableOn_Icc.mono_set
    (t := Icc ((0:ℝ),0) (1,1))
  intro z hz
  have h := hs hz
  exact ⟨⟨h.1.1.le,h.2.1.le⟩,⟨h.1.2.le,h.2.2.le⟩⟩

private theorem measurableSet_omitted (η : ℝ) : MeasurableSet (omittedRegion η) := by
  unfold omittedRegion unitSquare
  exact (measurableSet_Ioo.prod measurableSet_Ioo).inter
    ((measurableSet_lt measurable_const measurable_fst).union
      (measurableSet_lt measurable_const measurable_snd))

private theorem integrableOn_radialSectorDensity {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hsub : s ⊆ unitSquare) :
    IntegrableOn (radialSectorDensity n k) s (volume.prod volume) := by
  apply (integrableOn_majorant hsub).mono' (measurable_radialSectorDensity n k).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hs] with z hz
  obtain ⟨h0,h1⟩ := radialSectorDensity_bounds hn k (hsub hz)
  simpa only [Real.norm_of_nonneg h0] using h1
end CVQKD.Gaussian
end

/-! # The p=q=2 scalar radial-tail theorem

The integrand is the literal degree probability times the radial density in
Section 3 of the manuscript. Integrability, singular endpoint cancellation,
finite-sum integration, the union bound and exact beta normalization are proved.
The result includes the literal half-open omitted domain and the exact original
prefactor. No coherent-state resolution or operator theorem is assumed here.
-/
open MeasureTheory Set Filter
open scoped BigOperators
open CVQKD
open CVQKD.Gaussian

theorem solution {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (η : ℝ) :
    IntegrableOn (radialSectorDensity n k) (omittedRegion η) (volume.prod volume) ∧
      0 ≤ radialTail n k η := by
  refine ⟨integrableOn_radialSectorDensity hn k (measurableSet_omitted η) (fun _ hz => hz.1), ?_⟩
  exact setIntegral_nonneg (measurableSet_omitted η)
    (fun z hz => (radialSectorDensity_bounds hn k hz.1).1)
