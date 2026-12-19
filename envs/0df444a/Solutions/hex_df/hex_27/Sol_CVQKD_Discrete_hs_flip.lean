-- Prove2me | solution 1 for CVQKD.Discrete.hs_flip
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:20:15.459412+00:00
-- url     : https://prove2.me/submissions/8bb50b3e-7bc2-4599-907f-e012aa77fa90

import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem solution (b : HilbertBasis I ℂ H) (d : HilbertBasis J ℂ G) (D : G →L[ℂ] H) :
    (∑' j, ENNReal.ofReal (‖D (d j)‖^2)) =
      ∑' i, ENNReal.ofReal (‖adjoint D (b i)‖^2) := by
  simp_rw [hilbertBasis_norm_sq_ofReal b,hilbertBasis_norm_sq_ofReal d]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun i => tsum_congr fun j => by
    rw [adjoint_inner_right,norm_inner_symm]
