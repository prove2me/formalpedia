-- Prove2me | solution 1 for CVQKD.Discrete.continuous_amplitude
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:29.262245+00:00
-- url     : https://prove2.me/submissions/2ddcfadf-4dc1-4aff-b8f4-04482d8d0003

import Definitions.hex_fc.hex_43.Def_CVQKD_Discrete_Gaussian_Amplitude
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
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
variable {M E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution : Continuous
    (amplitude : EveSpace (Occupation M) E → Space M →L[ℂ] E) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul ?_)
  intro x y
  have he : amplitude x - amplitude y = amplitude (x-y) := by
    apply adjoint.injective
    rw [map_sub]
    ext u d
    simp only [sub_apply,lp.coeFn_sub,Pi.sub_apply,amplitude_adjoint,inner_sub_left]
  rw [dist_eq_norm,dist_eq_norm,he,amplitude,adjoint.norm_map,NNReal.coe_one,one_mul]
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
