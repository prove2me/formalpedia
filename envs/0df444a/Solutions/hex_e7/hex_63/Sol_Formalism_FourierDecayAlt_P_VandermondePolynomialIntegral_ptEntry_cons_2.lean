-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.ptEntry_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:15:40.651271+00:00
-- url     : https://prove2.me/submissions/8802f94f-19ee-403e-a6d4-0bcc3efe480c

import Definitions.hex_4f.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixFirstLineZero
import Definitions.hex_5e.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixRightTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.PBG
theorem solution (s1 : ℕ) (t1 : ℂ) (rest : C.LPt) (a b : ℕ) :
    D.ptEntry ((s1, t1) :: rest) a b =
      if a < s1 ∧ b < s1 then (if a + b + 1 = s1 then t1 else 0)
      else if s1 ≤ a ∧ s1 ≤ b then D.ptEntry rest (a - s1) (b - s1) else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
