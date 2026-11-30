-- Prove2me | Theorems.hex_31.hex_31.Thm_Formalism_FourierDecayAlt_P_G4_upper_injective
-- name    : Formalism.FourierDecayAlt.P.G4.upper_injective
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:41:48.087804+00:00
-- url     : https://prove2.me/theorems/3131f305-6368-4386-82fb-de00826bb209
-- title:
--   G4: upper injective
-- statement:
--   The G4 construction uses the upper injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StabilizerBlockPoint.lean#L213-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StabilizerBlockPoint.lean#L213-L217

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.FourierDecayAlt.G
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.G4

theorem Formalism.FourierDecayAlt.P.G4.upper_injective {d : ℕ} {v v' : UT d → ℂ} (h : upper v = upper v') : v = v' := by sorry
