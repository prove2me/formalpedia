-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBG.prod_ep_xR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:40:07.554268+00:00
-- url     : https://prove2.me/submissions/57aa2443-360c-48aa-b546-6cfcad9a22b8

import Definitions.hex_b2.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHead
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_67.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHeadV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt.C3 Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.SignAntidiagonal
variable {A : Type} [Ring A] [Algebra ℂ A] {k r : ℕ}
theorem solution (m : ℕ) (hm : m ≤ r) :
    ∏ l : Fin m, ep (xR k r m hm l) = ∏ l : Fin m, (-1 : ℂ) ^ (l : ℕ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
