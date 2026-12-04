-- Prove2me | Theorems.hex_0d.hex_b6.Thm_P2M_Formalism_FourierDecayAlt_P_CutSE_comm_inv__06a757891a3f
-- name    : P2M_Formalism_FourierDecayAlt_P_CutSE_comm_inv__06a757891a3f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:02:27.602587+00:00
-- url     : https://prove2.me/theorems/0db6373f-33bd-5102-8af2-dd1a2f921ff1
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut SE comm inv  06a757891a3f: P2 M Formalism Fourier Decay Alt P Cut SE comm inv  06a757891a3f
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut SE comm inv  06a757891a3f construction uses the P2 M Formalism Fourier Decay Alt P Cut SE comm inv  06a757891a3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SiteZeroMatrixEntry.lean#L171-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SiteZeroMatrixEntry.lean#L171-L177

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_9e.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SiteZeroMatrixEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

theorem P2M_Formalism_FourierDecayAlt_P_CutSE_comm_inv__06a757891a3f {a b bi : A} (h : Commute a b) (h1 : b * bi = 1) (h2 : bi * b = 1) : Commute a bi := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutSE».«comm_inv'» := P2M_Formalism_FourierDecayAlt_P_CutSE_comm_inv__06a757891a3f
