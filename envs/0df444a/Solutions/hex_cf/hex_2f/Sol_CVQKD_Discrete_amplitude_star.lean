-- Prove2me | solution 1 for CVQKD.Discrete.amplitude_star
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:41.460228+00:00
-- url     : https://prove2.me/submissions/d5c182e9-4729-42c0-94e9-0b2fca0a5ff9

import Definitions.hex_fc.hex_43.Def_CVQKD_Discrete_Gaussian_Amplitude
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {m n : ℕ} {M H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem solution (ψ : EveSpace (Occupation M) H) (v : Space M) :
    amplitude ψ (star v) = eveBra v ψ := by
  apply ext_inner_left ℂ
  intro u
  rw [← adjoint_inner_left,inner_eveBra]
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro d
  simp only [lp.star_apply,eveCoordinate_apply,amplitude_adjoint,RCLike.inner_apply,
    inner_conj_symm]
  exact mul_comm _ _
