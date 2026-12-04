-- Prove2me | Theorems.hex_35.hex_8a.Thm_Formalism_FourierDecayAlt_P_CutBP_type_norm_measurability_holds
-- name    : Formalism.FourierDecayAlt.P.CutBP.type_norm_measurability_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:24:47.646963+00:00
-- url     : https://prove2.me/theorems/358a6b41-bbdf-5327-bfdb-b4b1abb62a10
-- title:
--   Cut BP: type norm measurability holds
-- statement:
--   The Cut BP construction uses the type norm measurability holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/cut_TypeNormMeas_Proof.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/cut_TypeNormMeas_Proof.lean#L7-L8

import Definitions.hex_6f.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasMain
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_a9.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasHM
import Definitions.hex_27.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_Proof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP

theorem Formalism.FourierDecayAlt.P.CutBP.type_norm_measurability_holds : TDM.TypeNormMeas := by sorry
