-- Prove2me | Theorems.hex_37.hex_93.Thm_P2M_Formalism_FourierDecayAlt_P_CutSH_fsv_contDiff__c5bda8cab07e
-- name    : P2M_Formalism_FourierDecayAlt_P_CutSH_fsv_contDiff__c5bda8cab07e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:00:57.181479+00:00
-- url     : https://prove2.me/theorems/3793bff0-227a-5631-b6ce-9a154845037e
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut SH fsv cont Diff  c5bda8cab07e: P2 M Formalism Fourier Decay Alt P Cut SH fsv cont Diff  c5bda8cab07e
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut SH fsv cont Diff  c5bda8cab07e construction uses the P2 M Formalism Fourier Decay Alt P Cut SH fsv cont Diff  c5bda8cab07e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHAsm.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHAsm.lean#L24-L29

import Definitions.hex_66.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH2
import Definitions.hex_6b.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelPointCoordinates
import Definitions.hex_dd.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem P2M_Formalism_FourierDecayAlt_P_CutSH_fsv_contDiff__c5bda8cab07e (s : ℂ) : ContDiff ℝ ∞ (fsv s) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutSH».«fsv_contDiff'» := P2M_Formalism_FourierDecayAlt_P_CutSH_fsv_contDiff__c5bda8cab07e
