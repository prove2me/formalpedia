-- Prove2me | Theorems.hex_29.hex_44.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_bSt_pos_loc
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.bSt_pos_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:20:48.575513+00:00
-- url     : https://prove2.me/theorems/29448da5-aa7a-5e43-8b80-798dc1930d88
-- title:
--   Form Norm Sum Identities: b St pos loc
-- statement:
--   The Form Norm Sum Identities construction uses the b St pos loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L174-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L174-L178

import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt MeasureTheory NumberField
noncomputable section

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.bSt_pos_loc (κ : ℝ) (hκ : 0 < κ) (p : C.LPt) : 0 < D.bSt κ p := by sorry
