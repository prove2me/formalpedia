-- Prove2me | Theorems.hex_32.hex_86.Thm_Formalism_FourierDecayAlt_P_CutEX_isClosed_upUni
-- name    : Formalism.FourierDecayAlt.P.CutEX.isClosed_upUni
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:34:47.996024+00:00
-- url     : https://prove2.me/theorems/328662f2-34da-540f-8ca2-febe47147cb3
-- title:
--   Cut EX: is Closed up Uni
-- statement:
--   The Cut EX construction uses the is Closed up Uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXAsm.lean#L57-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXAsm.lean#L57-L68

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_6d.hex_2d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXp
import Definitions.hex_ac.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameTransportToLastLevel
import Definitions.hex_3d.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstBasisVectorIsRadialSlice
import Definitions.hex_db.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbRadHeadOf
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_56.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXAsm
import Theorems.hex_f8.hex_50.Thm_Formalism_DoubleCosetMeasures_P_GeneralLinearIntegersOpenCompact_isClosed_upUni
import Theorems.hex_bf.hex_eb.Thm_Formalism_DoubleCosetMeasures_P_Supp_isClosed_upUni

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutEX.isClosed_upUni (n : ℕ) : IsClosed {u : Matrix (Fin n) (Fin n) ℂ | Formalism.DoubleCosetMeasures.IsUpUni u} := by sorry
