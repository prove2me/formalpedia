-- Prove2me | Theorems.hex_0c.hex_f6.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_three_level_le_eps_prime
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.three_level_le_eps_prime
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T19:09:10.04138+00:00
-- url     : https://prove2.me/theorems/0cf606db-bc84-5917-81c9-e1c8d2a48151
-- title:
--   Genus Gluing: three level le eps prime
-- statement:
--   The Genus Gluing construction uses the three level le eps prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXNum.lean#L154-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXNum.lean#L154-L176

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

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.three_level_le_eps_prime {C0 Cde CE1 CE2 : ℝ} {X : Loc} (St : Std C0 Cde CE1 CE2 1 X) :
    3 * (X.N1 : ℝ) ≤ eps X C0 * X.p := by sorry
