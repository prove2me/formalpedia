-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.capaVpM_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:33:35.078489+00:00
-- url     : https://prove2.me/submissions/9e115f6e-5834-4c4f-9b81-b1860332cb45

import Definitions.hex_a8.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapA
import Definitions.hex_be.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRModelV
import Definitions.hex_b1.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRDrTr
import Definitions.hex_e4.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAVTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Gauge Gauge.VLem
noncomputable section
variable (P : M.Par) (L : R.LevelData (MA.A P (MA.DQ P)) P.r)
theorem solution (Y : ℂ) : capaVpM P L Y 0 = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
