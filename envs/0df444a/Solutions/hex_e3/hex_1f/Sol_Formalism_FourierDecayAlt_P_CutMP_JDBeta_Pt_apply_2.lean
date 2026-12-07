-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.JDBeta.Pt_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:56:44.7881+00:00
-- url     : https://prove2.me/submissions/e80815f1-3711-4f90-8d3d-126de7630ce5

import Definitions.hex_02.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPRad
import Definitions.hex_82.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPBeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JDBeta
open Formalism.FourierDecayAlt.P.CutMP Matrix
noncomputable section
variable {k r : ℕ}
theorem solution (t : Fin (k + 1)) (q : Fin (2 * r + k + 1)) : Pt k r t q = ptv k r t q := by 
  rfl
