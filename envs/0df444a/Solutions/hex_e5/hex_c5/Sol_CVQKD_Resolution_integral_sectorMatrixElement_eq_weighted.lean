-- Prove2me | solution 1 for CVQKD.Resolution.integral_sectorMatrixElement_eq_weighted
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:56.791852+00:00
-- url     : https://prove2.me/submissions/05c24280-e6d0-4706-b621-b6dc58cb26cf

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem sectorMatrixElement_eq_det_smul (n k l : ℕ) (u v : PhysicalSpace n)
    {A : ParameterMatrix} (hA : A ∈ matrixBall) :
    sectorMatrixElement n k l u v A =
      normalizingDeterminant A ^ n • rawSectorMatrixElement n k l u v A := by
  simp only [sectorMatrixElement, normalizedSector, inner_smul_right_eq_smul,
    inner_smul_left_eq_smul, smul_mul_smul_comm]
  rw [← sq]
  change coherentPrefactor n A ^ 2 • rawSectorMatrixElement n k l u v A = _
  rw [coherentPrefactor_sq n A hA]

/-- Exact pointwise cancellation on the open matrix ball, including singular matrices. -/
private theorem manuscriptDensity_smul_sectorMatrixElement {n : ℕ} (hn : 4 ≤ n)
    (k l : ℕ) (u v : PhysicalSpace n) {A : ParameterMatrix} (hA : A ∈ matrixBall) :
    manuscriptDensity n A • sectorMatrixElement n k l u v A =
      (Gaussian.aN n / Real.pi ^ 4 * normalizingDeterminant A ^ (n - 4)) •
        rawSectorMatrixElement n k l u v A := by
  rw [sectorMatrixElement_eq_det_smul n k l u v hA, smul_smul]
  congr 1
  rw [pow_sub₀ _ (normalizingDeterminant_pos_of_mem hA).ne' hn, manuscriptDensity, inv_pow]
  ring
end CVQKD.Resolution
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution {n : ℕ} (hn : 4 ≤ n)
    (k l : ℕ) (u v : PhysicalSpace n) :
    (∫ A, sectorMatrixElement n k l u v A ∂manuscriptMeasure n) =
      ∫ A in matrixBall,
        (Gaussian.aN n / Real.pi ^ 4 * normalizingDeterminant A ^ (n - 4)) •
          rawSectorMatrixElement n k l u v A := by
  change (∫ A, sectorMatrixElement n k l u v A
    ∂(volume.restrict matrixBall).withDensity (fun A => ENNReal.ofReal (manuscriptDensity n A))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_manuscriptDensity n).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_matrixBall] with A hA
  rw [ENNReal.toReal_ofReal (manuscriptDensity_nonneg hn A)]
  exact manuscriptDensity_smul_sectorMatrixElement hn k l u v hA
