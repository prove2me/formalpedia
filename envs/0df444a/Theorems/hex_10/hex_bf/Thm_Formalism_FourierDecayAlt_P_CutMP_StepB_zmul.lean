-- Prove2me | Theorems.hex_10.hex_bf.Thm_Formalism_FourierDecayAlt_P_CutMP_StepB_zmul
-- name    : Formalism.FourierDecayAlt.P.CutMP.StepB.zmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:24:49.038903+00:00
-- url     : https://prove2.me/theorems/10bf6990-3e8c-5902-98e6-add87b07c365
-- title:
--   Step B: zmul
-- statement:
--   The Step B construction uses the zmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepBRules.lean#L143-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepBRules.lean#L143-L144

import Definitions.hex_5d.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPTop
import Definitions.hex_43.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QminorZero
import Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Definitions.hex_1f.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepBRules
import Theorems.hex_0a.hex_e3.Thm_PI_UnitaryGroupMassFormula_QmBorderES_zmul
import Theorems.hex_bd.hex_d6.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_zmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.StepB
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx3 Formalism.FourierDecayAlt.P.WeylCellAction
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.StepB.zmul {A : Type} [Ring A] [Algebra ℂ A] (z : ℤ) (x : A) : ((z : ℤ) : A) * x = ((z : ℂ)) • x := by sorry
