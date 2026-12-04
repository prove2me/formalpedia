-- Prove2me | Theorems.hex_21.hex_90.Thm_Formalism_FourierDecayAlt_P_radial_slice_top
-- name    : Formalism.FourierDecayAlt.P.radial_slice_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:01:07.942765+00:00
-- url     : https://prove2.me/theorems/2190dfeb-ea06-5c7e-9d44-d692bff9706c
-- title:
--   P: radial slice top
-- statement:
--   The P construction uses the radial slice top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXRadSliceTop.lean#L12-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXRadSliceTop.lean#L12-L30

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_d0.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXRadSliceTop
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
open Formalism.FourierDecayAlt

theorem Formalism.FourierDecayAlt.P.radial_slice_top : CutEX.RadSliceTop := by sorry
