-- Prove2me | solution 1 for CVQKD.Resolution.measurable_matrix_inverse
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:08.790389+00:00
-- url     : https://prove2.me/submissions/bb8db51e-09ff-4ae0-a4f3-8e15d8b0ea7f

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Order.Compact

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory Set
open scoped ComplexOrder Matrix.Norms.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution : Measurable (fun X : ParameterMatrix => X⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
