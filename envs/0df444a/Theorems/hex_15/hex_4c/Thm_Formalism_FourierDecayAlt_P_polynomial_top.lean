-- Prove2me | Theorems.hex_15.hex_4c.Thm_Formalism_FourierDecayAlt_P_polynomial_top
-- name    : Formalism.FourierDecayAlt.P.polynomial_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:14:59.419615+00:00
-- url     : https://prove2.me/theorems/154c3b44-0c1c-5793-acaf-3a066ddd9498
-- title:
--   P: polynomial top
-- statement:
--   The P construction uses the polynomial top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RaisingLoweringRelations.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RaisingLoweringRelations.lean#L21-L21

import Definitions.hex_fe.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolyTopOf
import Definitions.hex_6f.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RaisingLoweringRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.polynomial_top : PBN.PolyTop := by sorry
