-- Prove2me | solution 1 for CVQKD.Discrete.OpticalTilt.rescale_integral
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:51:49.754059+00:00
-- url     : https://prove2.me/submissions/b34f78f4-b1ab-42e0-a6f5-4efc22bcfe02

import Definitions.hex_8a.hex_b3.Def_CVQKD_Discrete_Protocol_TiltMeasure
import Definitions.hex_e2.hex_6e.Def_CVQKD_Discrete_Protocol_Transform
import Definitions.hex_e6.hex_ae.Def_CVQKD_Discrete_Protocol_Transport
import Definitions.hex_42.hex_ba.Def_CVQKD_Parallel_SourceReplacement_Law
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-! Transport of the actual weak quadratic form through arbitrary complex
coherent superpositions. No mixed-overlap assumptions. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
variable {n : ℕ} (T : OpticalTilt)
open CVQKD.Parallel.SourceReplacement
open CVQKD.Discrete.OpticalTilt

theorem solution (g : Records n → ℝ) :
    (∫ x : Outcome n, ∫ y : Outcome n, (T.u*T.v)^(2*n) * g (T.rescale (x,y))) =
      ∫ x : Outcome n, ∫ y : Outcome n, g (x,y) := by
  have he (x : Outcome n) : (∫ y : Outcome n, g (T.rescale (x,y))) =
      (T.v ^ (2*n))⁻¹ * ∫ y : Outcome n, g (T.u • x,y) := by
    have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Outcome n))
      (fun y => g (T.u • x,y)) T.v (hR := T.hv.le)
    rw [real_dimension, smul_eq_mul] at h
    exact h
  simp_rw [integral_const_mul, he]
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Outcome n))
    (fun x => ∫ y : Outcome n, g (x,y)) T.u (hR := T.hu.le)
  rw [real_dimension, smul_eq_mul] at h
  rw [integral_const_mul, h, mul_pow]
  have hu := T.hu
  have hv := T.hv
  field_simp
