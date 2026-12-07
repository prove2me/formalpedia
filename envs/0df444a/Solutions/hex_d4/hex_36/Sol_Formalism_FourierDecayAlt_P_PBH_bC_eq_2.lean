-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBH.bC_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:41:29.545678+00:00
-- url     : https://prove2.me/submissions/d1ae918d-4f96-4f4e-b581-fe0734495c60

import Definitions.hex_54.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterProductMatrix
import Definitions.hex_d8.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurePreservingSndEmptyBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.style.haveILetI false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
theorem solution (x : U.RC k j (1 + ρ)) : bC x = tauB (aC x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
