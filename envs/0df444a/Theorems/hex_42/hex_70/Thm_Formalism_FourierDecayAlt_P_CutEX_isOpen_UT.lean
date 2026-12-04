-- Prove2me | Theorems.hex_42.hex_70.Thm_Formalism_FourierDecayAlt_P_CutEX_isOpen_UT
-- name    : Formalism.FourierDecayAlt.P.CutEX.isOpen_UT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:35:00.672833+00:00
-- url     : https://prove2.me/theorems/4270eae3-3ed7-5c1b-87d9-3ec8445a527f
-- title:
--   Cut EX: is Open UT
-- statement:
--   The Cut EX construction uses the is Open UT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXAsm.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXAsm.lean#L19-L25

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_6d.hex_2d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXp
import Definitions.hex_ac.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameTransportToLastLevel
import Definitions.hex_3d.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstBasisVectorIsRadialSlice
import Definitions.hex_db.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbRadHeadOf
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_56.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXAsm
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

theorem Formalism.FourierDecayAlt.P.CutEX.isOpen_UT (k r : ℕ) (z z' : Fin (2 * (r - r) + k + 1) → ℂ) : IsOpen (UT k r z z') := by sorry
