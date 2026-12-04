-- Prove2me | Theorems.hex_03.hex_8b.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_top_root_ne_zero
-- name    : Formalism.FourierDecayAlt.P.CutBP.GT.top_root_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:39:56.55978+00:00
-- url     : https://prove2.me/theorems/038b5029-74d8-5e1d-ad2f-873b3b10bc47
-- title:
--   GT: top root ne zero
-- statement:
--   The GT construction uses the top root ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermTopB.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermTopB.lean#L25-L27

import Definitions.hex_74.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTop
import Definitions.hex_3d.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCore
import Definitions.hex_0c.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.GT
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.GermRateSplit Finset Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.GT.top_root_ne_zero (m : ℕ) : l2T m ≠ 0 := by sorry
