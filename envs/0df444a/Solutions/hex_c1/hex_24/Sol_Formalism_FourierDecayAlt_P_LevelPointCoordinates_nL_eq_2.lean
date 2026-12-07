-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.nL_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:51:38.854629+00:00
-- url     : https://prove2.me/submissions/f1d09ca2-eab0-445e-a9d5-c55519149f58

import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r j : ℕ}
theorem solution (hj : j + 1 ≤ r) (a : Fin j → ℂ) : nL k r j hj a = 1 + nN k r j hj a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
