-- Prove2me | Theorems.hex_04.hex_c6.Thm_Formalism_FourierDecayAlt_P_minor_cell_of_parts
-- name    : Formalism.FourierDecayAlt.P.minor_cell_of_parts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:33:45.652298+00:00
-- url     : https://prove2.me/theorems/04c66629-266a-56ad-b6ce-e269c9e2412d
-- title:
--   P: minor cell of parts
-- statement:
--   The P construction uses the minor cell of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MinorCellOfPartsAlt.lean#L13-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MinorCellOfPartsAlt.lean#L13-L72

import Definitions.hex_43.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QminorZero
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_b8.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinorCellOfPartsAlt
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC

theorem Formalism.FourierDecayAlt.P.minor_cell_of_parts : PBN.MinorCellOfParts := by sorry
