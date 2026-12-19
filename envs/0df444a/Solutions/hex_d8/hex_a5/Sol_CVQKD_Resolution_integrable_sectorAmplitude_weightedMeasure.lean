-- Prove2me | solution 1 for CVQKD.Resolution.integrable_sectorAmplitude_weightedMeasure
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:49.722696+00:00
-- url     : https://prove2.me/submissions/acd185fa-37fd-4d11-9134-22e47bd05bf5

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_85.hex_0a.Def_CVQKD_Resolution_AmplitudeAnalysis
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_18.hex_74.Def_CVQKD_Resolution_SectorSpan
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Theorems.hex_06.hex_19.Thm_CVQKD_Resolution_matrixBall_subset_closedBall

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem integrableOn_weighted_sectorAmplitude (m n k : ℕ) (u : PhysicalSpace n) :
    IntegrableOn (fun A : ParameterMatrix => normalizingDeterminant A ^ m •
      inner ℂ u (coherentSector n k A)) matrixBall volume := by
  have hc := (continuous_normalizingDeterminant.pow m).smul (continuous_sectorAmplitude n k u)
  exact (hc.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : ParameterMatrix) 1)).mono_set matrixBall_subset_closedBall
end CVQKD.Resolution
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution {n : ℕ} (hn : 4 ≤ n)
    (k : ℕ) (u : PhysicalSpace n) :
    Integrable (fun A : ParameterMatrix => inner ℂ u (coherentSector n k A))
      (weightedMeasure n) := by
  unfold weightedMeasure
  apply (integrable_withDensity_iff_integrable_smul'
    (continuous_weightedDensity n).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).2
  apply ((integrableOn_weighted_sectorAmplitude (n - 4) n k u).smul
    (Gaussian.aN n / Real.pi ^ 4)).congr
  filter_upwards [ae_restrict_mem measurableSet_matrixBall] with A hA
  rw [ENNReal.toReal_ofReal (weightedDensity_nonneg hn hA), weightedDensity, mul_smul]
  rfl
