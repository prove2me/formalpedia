-- Prove2me | Theorems.hex_22.hex_f8.Thm_Formalism_MainNotions_DIV_normU_le_of_Set
-- name    : Formalism.MainNotions.DIV.normU_le_of_Set
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:21:19.008895+00:00
-- url     : https://prove2.me/theorems/22f8d37f-758c-5605-acc0-3bfbd16cd895
-- title:
--   DIV: norm U le of Set
-- statement:
--   The DIV construction uses the norm U le of Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L505-L615
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L505-L615

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions

theorem Formalism.MainNotions.DIV.normU_le_of_Set (D : D7) (L : SizeData₂ D) (Cn CP AP Cq Cs : ℝ) (hCn : 0 ≤ Cn) (j : ℕ)
    (w : D.what₂.Tau → ℤ) (hSet : placeRankTwoOne.SizeSettingLemmaThree D L Cn CP AP Cq j w) (hSz : placeRankTwoOne.Sizes D L Cs)
    (hEta : Formalism.MainNotions.SizeEta L) :
    placeRankTwoOne.normU D j w ≤ (7 + Cn) * ((D.R.f : ℝ) * D.R.m * L.sc.b) := by sorry
