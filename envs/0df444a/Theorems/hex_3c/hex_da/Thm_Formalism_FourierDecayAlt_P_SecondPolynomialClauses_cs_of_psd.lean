-- Prove2me | Theorems.hex_3c.hex_da.Thm_Formalism_FourierDecayAlt_P_SecondPolynomialClauses_cs_of_psd
-- name    : Formalism.FourierDecayAlt.P.SecondPolynomialClauses.cs_of_psd
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:26:18.511801+00:00
-- url     : https://prove2.me/theorems/3cda321d-f088-4409-8794-1877e10c76e4
-- title:
--   Second Polynomial Clauses: cs of psd
-- statement:
--   The Second Polynomial Clauses construction uses the cs of psd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SecondPolynomialClauses.lean#L82-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SecondPolynomialClauses.lean#L82-L94

import Definitions.hex_03.hex_ff.Def_Formalism_HermitianCurvature_LowerBlockNormalisedBoundFromComponents
import Definitions.hex_62.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondPolynomialClauses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped ComplexOrder
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SecondPolynomialClauses
open Formalism.FourierDecayAlt.PairingProductCorollary

theorem Formalism.FourierDecayAlt.P.SecondPolynomialClauses.cs_of_psd {V : Type} [AddCommGroup V] [Module ℂ V] (R : Formalism.FourierDecayAlt.F7.Sesq V) (hR : PSD R)
    (x y : V) : ‖R x y‖ ^ 2 ≤ (R x x).re * (R y y).re := by sorry
