-- Prove2me | Theorems.hex_0b.hex_a9.Thm_Formalism_MainNotions_ColumnSystems_WindowHypotheses_cleaning_budget_nonneg
-- name    : Formalism.MainNotions.ColumnSystems.WindowHypotheses.cleaning_budget_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:17:39.75406+00:00
-- url     : https://prove2.me/theorems/0ba94269-1046-5792-921d-6b3bf93a9851
-- title:
--   Window Hypotheses: cleaning budget nonneg
-- statement:
--   The Window Hypotheses construction uses the cleaning budget nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSystems.lean#L339-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSystems.lean#L339-L342

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_42.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_ObjBridge
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.WindowHypotheses.cleaning_budget_nonneg {C0 CYb Cde Ck CD Cb : ℝ} {X : Loc} (h : WindowHypotheses C0 CYb Cde Ck CD Cb X) : 0 ≤ X.J0 C0 := by sorry
