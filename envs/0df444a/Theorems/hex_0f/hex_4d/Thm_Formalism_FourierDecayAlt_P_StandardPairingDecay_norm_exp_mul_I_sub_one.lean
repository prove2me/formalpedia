-- Prove2me | Theorems.hex_0f.hex_4d.Thm_Formalism_FourierDecayAlt_P_StandardPairingDecay_norm_exp_mul_I_sub_one
-- name    : Formalism.FourierDecayAlt.P.StandardPairingDecay.norm_exp_mul_I_sub_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:13:11.335694+00:00
-- url     : https://prove2.me/theorems/0f4d537b-fca2-57ff-8ed3-f7feb59b83a3
-- title:
--   Standard Pairing Decay: norm exp mul I sub one
-- statement:
--   The Standard Pairing Decay construction uses the norm exp mul I sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormExpMulISubOne.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormExpMulISubOne.lean#L13-L23

import Definitions.hex_b3.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVnice
import Definitions.hex_e6.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormExpMulISubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StandardPairingDecay
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.StandardPairingDecay.norm_exp_mul_I_sub_one (y : ℝ) : ‖Complex.exp ((y : ℂ) * I) - 1‖ ≤ |y| := by sorry
