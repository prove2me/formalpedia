-- Prove2me | Theorems.hex_11.hex_17.Thm_P2M_Formalism_FourierDecayAlt_P_CutSH_fsv_mul__34b282f0a99b
-- name    : P2M_Formalism_FourierDecayAlt_P_CutSH_fsv_mul__34b282f0a99b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:00:26.201805+00:00
-- url     : https://prove2.me/theorems/11178186-43ef-5ad8-a899-47c6d2e24cc5
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut SH fsv mul  34b282f0a99b: P2 M Formalism Fourier Decay Alt P Cut SH fsv mul  34b282f0a99b
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut SH fsv mul  34b282f0a99b construction uses the P2 M Formalism Fourier Decay Alt P Cut SH fsv mul  34b282f0a99b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHAsm.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHAsm.lean#L17-L22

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

theorem P2M_Formalism_FourierDecayAlt_P_CutSH_fsv_mul__34b282f0a99b (s s' t : ℂ) : fsv s t * fsv s' t = fsv (s + s') t := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutSH».«fsv_mul'» := P2M_Formalism_FourierDecayAlt_P_CutSH_fsv_mul__34b282f0a99b
