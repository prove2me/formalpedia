-- Prove2me | Theorems.hex_25.hex_14.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_coefficient_vector_commutation
-- name    : Formalism.FourierDecayAlt.P.CutMP.ER.coefficient_vector_commutation
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:54:18.140564+00:00
-- url     : https://prove2.me/theorems/25140171-bfc9-5c04-b174-0e50c40203f5
-- title:
--   ER: coefficient vector commutation
-- statement:
--   The ER construction uses the coefficient vector commutation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERComm.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERComm.lean#L11-L22

import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
import Definitions.hex_a7.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnFoldRev
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_4e.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism.REAL Formalism.QuantumDeterminants
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER

theorem Formalism.FourierDecayAlt.P.CutMP.ER.coefficient_vector_commutation : CVComm := by sorry
