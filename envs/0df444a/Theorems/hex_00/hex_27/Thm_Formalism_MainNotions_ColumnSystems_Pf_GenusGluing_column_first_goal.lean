-- Prove2me | Theorems.hex_00.hex_27.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_column_first_goal
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.column_first_goal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:10:05.174616+00:00
-- url     : https://prove2.me/theorems/0027c729-d28d-5c5d-b755-d8cf29082094
-- title:
--   Genus Gluing: column first goal
-- statement:
--   The Genus Gluing construction uses the column first goal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXNum.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXNum.lean#L88-L91

import Definitions.hex_d3.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColNumDef
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Definitions.hex_4f.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.column_first_goal {S mu NE eps A0 B : ℝ} (hS : S ≤ 2 * (eps * A0) + NE) (hmu : mu + NE ≤ B) (hB : B ≤ 4 * (eps * A0))
    (heps : eps ≤ 1 / 240) (hA0 : 0 ≤ A0) : S + mu ≤ A0 := by sorry
