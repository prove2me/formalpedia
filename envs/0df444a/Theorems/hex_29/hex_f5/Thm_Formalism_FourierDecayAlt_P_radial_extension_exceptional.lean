-- Prove2me | Theorems.hex_29.hex_f5.Thm_Formalism_FourierDecayAlt_P_radial_extension_exceptional
-- name    : Formalism.FourierDecayAlt.P.radial_extension_exceptional
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:44:29.211775+00:00
-- url     : https://prove2.me/theorems/29f5e33a-1f93-5af3-9294-6fa90906f017
-- title:
--   P: radial extension exceptional
-- statement:
--   The P construction uses the radial extension exceptional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXp.lean#L77-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXp.lean#L77-L77

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_a6.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensityOfParts
import Definitions.hex_75.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceContOn
import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_6d.hex_2d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.radial_extension_exceptional : CutEX.RadExt := by sorry
