-- Prove2me | Theorems.hex_3e.hex_35.Thm_Formalism_FourierDecayAlt_P_ChebyshevExtremalPolynomials_node_mul_U
-- name    : Formalism.FourierDecayAlt.P.ChebyshevExtremalPolynomials.node_mul_U
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:57:21.504175+00:00
-- url     : https://prove2.me/theorems/3e351c42-63c4-44b0-9b5d-51682cb577fb
-- title:
--   Chebyshev Extremal Polynomials: node mul U
-- statement:
--   The Chebyshev Extremal Polynomials construction uses the node mul U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChebyshevExtremalPolynomials.lean#L80-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChebyshevExtremalPolynomials.lean#L80-L107

import Definitions.hex_2f.hex_45.Def_Formalism_HermitianCurvature_LevelRecursionCondNeeded
import Definitions.hex_0d.hex_b9.Def_Formalism_LatticeRigidity_HeightMinimum_ChebyshevLeadingCoeffHolds
import Mathlib
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.ChebyshevExtremalPolynomials
open Finset Polynomial Formalism.FourierDecayAlt.F7

theorem Formalism.FourierDecayAlt.P.ChebyshevExtremalPolynomials.node_mul_U (m : ℕ) (j : Fin (m + 2)) :
    nd (m + 1) j * (Chebyshev.U ℝ (m:ℤ)).eval (nd (m + 1) j) =
      if (j:ℕ) = 0 ∨ (j:ℕ) = m + 1 then (-1) ^ (j:ℕ) * ((m:ℝ) + 1) else 0 := by sorry
