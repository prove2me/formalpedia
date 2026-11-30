-- Prove2me | Theorems.hex_30.hex_75.Thm_P2M_Formalism_FourierDecayAlt_P_JCTx5_continuous__Lev_c1145ca8eab2
-- name    : P2M_Formalism_FourierDecayAlt_P_JCTx5_continuous__Lev_c1145ca8eab2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:57:19.967614+00:00
-- url     : https://prove2.me/theorems/3075c654-7825-5315-8f9d-ae439b57293d
-- title:
--   P2 M Formalism Fourier Decay Alt P JCTx5 continuous  Lev c1145ca8eab2: P2 M Formalism Fourier Decay Alt P JCTx5 continuous  Lev c1145ca8eab2
-- statement:
--   The P2 M Formalism Fourier Decay Alt P JCTx5 continuous  Lev c1145ca8eab2 construction uses the P2 M Formalism Fourier Decay Alt P JCTx5 continuous  Lev c1145ca8eab2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelsOfBuiltSetting.lean#L210-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelsOfBuiltSetting.lean#L210-L218

import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k i r' : ℕ}
variable {Wp : Type*} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]

theorem P2M_Formalism_FourierDecayAlt_P_JCTx5_continuous__Lev_c1145ca8eab2 : Continuous (ιLev k i r') := by sorry

alias «Formalism».«FourierDecayAlt».«P».«JCTx5».«continuous_ιLev» := P2M_Formalism_FourierDecayAlt_P_JCTx5_continuous__Lev_c1145ca8eab2
