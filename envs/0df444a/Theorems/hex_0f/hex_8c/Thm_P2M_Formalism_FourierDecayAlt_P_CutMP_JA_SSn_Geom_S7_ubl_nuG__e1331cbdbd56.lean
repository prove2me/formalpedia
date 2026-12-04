-- Prove2me | Theorems.hex_0f.hex_8c.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_ubl_nuG__e1331cbdbd56
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_ubl_nuG__e1331cbdbd56
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:05:08.475289+00:00
-- url     : https://prove2.me/theorems/0f8ceac3-c7ae-5b73-8dcf-c3b3e48909a7
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S7 ubl nu G  e1331cbdbd56: P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S7 ubl nu G  e1331cbdbd56
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S7 ubl nu G  e1331cbdbd56 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom S7 ubl nu G  e1331cbdbd56 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomUBL.lean#L234-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomUBL.lean#L234-L250

import Definitions.hex_5c.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBLTools
import Definitions.hex_82.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
variable {k r : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_ubl_nuG__e1331cbdbd56 (h6 : UBLInvSqrt) {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z')
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) : UBL (nuG' z z') (geG k r z z' ε) n (r + 1) (2 * (r + 1)) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«JA».«SSn».«Geom».«S7».«ubl_nuG'» := P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_ubl_nuG__e1331cbdbd56
