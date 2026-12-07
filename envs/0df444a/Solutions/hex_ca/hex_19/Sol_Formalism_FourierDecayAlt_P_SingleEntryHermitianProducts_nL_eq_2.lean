-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.nL_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:44:26.075505+00:00
-- url     : https://prove2.me/submissions/f3513b17-a1c7-4229-b5ce-d607a7a09783

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_60.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HpkMulSingleEsI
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}
variable (j : ℕ) (hj : j + 1 ≤ r) (a : Fin j → ℂ)
theorem solution : LevelPointCoordinates.nL k r j hj a = 1 + Xn j hj a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
