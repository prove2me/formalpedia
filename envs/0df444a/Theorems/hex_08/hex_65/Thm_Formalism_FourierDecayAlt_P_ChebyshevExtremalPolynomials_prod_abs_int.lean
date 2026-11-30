-- Prove2me | Theorems.hex_08.hex_65.Thm_Formalism_FourierDecayAlt_P_ChebyshevExtremalPolynomials_prod_abs_int
-- name    : Formalism.FourierDecayAlt.P.ChebyshevExtremalPolynomials.prod_abs_int
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:57:29.660342+00:00
-- url     : https://prove2.me/theorems/086573db-9db9-4938-913b-8b4e719534bf
-- title:
--   Chebyshev Extremal Polynomials: prod abs int
-- statement:
--   The Chebyshev Extremal Polynomials construction uses the prod abs int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChebyshevExtremalPolynomials.lean#L238-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChebyshevExtremalPolynomials.lean#L238-L256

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

theorem Formalism.FourierDecayAlt.P.ChebyshevExtremalPolynomials.prod_abs_int (j k : ℕ) :
    ∏ i ∈ range (j + 1 + k), (if i = j then (1:ℝ) else |(j:ℝ) - i|) = j.factorial * k.factorial := by sorry
