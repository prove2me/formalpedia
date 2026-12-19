-- Prove2me | solution 1 for CVQKD.Resolution.integrableOn_weighted_rawSectorMatrixElement
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:27.503999+00:00
-- url     : https://prove2.me/submissions/598d066c-3d62-4385-b129-4299b4a3d6ce

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_06.hex_19.Thm_CVQKD_Resolution_matrixBall_subset_closedBall

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (n k l : ℕ)
    (u v : PhysicalSpace n) :
    IntegrableOn (fun A =>
      (Gaussian.aN n / Real.pi ^ 4 * normalizingDeterminant A ^ (n - 4)) •
        rawSectorMatrixElement n k l u v A) matrixBall volume := by
  have hcont : Continuous (fun A : ParameterMatrix =>
      (Gaussian.aN n / Real.pi ^ 4 * normalizingDeterminant A ^ (n - 4)) •
        rawSectorMatrixElement n k l u v A) := by
    exact (continuous_const.mul (continuous_normalizingDeterminant.pow (n - 4))).smul
      (continuous_rawSectorMatrixElement n k l u v)
  exact (hcont.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : ParameterMatrix) 1)).mono_set matrixBall_subset_closedBall
