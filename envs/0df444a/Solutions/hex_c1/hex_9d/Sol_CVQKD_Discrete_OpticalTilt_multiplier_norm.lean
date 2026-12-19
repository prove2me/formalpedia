-- Prove2me | solution 1 for CVQKD.Discrete.OpticalTilt.multiplier_norm
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:46:09.759731+00:00
-- url     : https://prove2.me/submissions/ca332674-7ba3-4e34-b03c-4084319d9951

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_b2.hex_02.Def_CVQKD_Components_OpticalRegrouping
import Definitions.hex_dd.hex_ba.Def_CVQKD_Components_OpticalTotality
import Definitions.hex_8a.hex_b3.Def_CVQKD_Discrete_Protocol_TiltMeasure
import Definitions.hex_e2.hex_6e.Def_CVQKD_Discrete_Protocol_Transform
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_85.hex_0a.Def_CVQKD_Resolution_AmplitudeAnalysis
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-! An exact identity of retained vectors for the affine change of variables.
The common phase is kept until after superposition. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
variable {n : ℕ} (T : OpticalTilt)
open CVQKD.Discrete.OpticalTilt

theorem solution (z : Records n) :
    ‖T.multiplier z‖ ^ 2 = (T.u*T.v) ^ (2*n) *
      Real.exp (-T.s * jointScore T.h T.a (T.rescale z)) := by
  rw [OpticalTilt.multiplier, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, sq_abs, Complex.norm_exp,
    ← Real.exp_nat_mul, pow_mul]
  congr 2
  simp only [OpticalTilt.phase, Complex.add_re, ← Complex.ofReal_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, jointScore]
  push_cast
  ring
