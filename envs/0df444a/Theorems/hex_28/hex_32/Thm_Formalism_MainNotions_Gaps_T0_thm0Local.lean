-- Prove2me | Theorems.hex_28.hex_32.Thm_Formalism_MainNotions_Gaps_T0_thm0Local
-- name    : Formalism.MainNotions.Gaps.T0.thm0Local
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:50.787348+00:00
-- url     : https://prove2.me/theorems/2832faf7-cd58-5d56-9939-0ee55caf2c1b
-- title:
--   T0: thm0 Local
-- statement:
--   The T0 construction uses the thm0 Local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/QlenEqZeroOfLe.lean#L136-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/QlenEqZeroOfLe.lean#L136-L158

import Definitions.hex_76.hex_56.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SUnitsEulerDifference
import Definitions.hex_53.hex_d9.Def_Formalism_FilteredPoleLength_LocalDescentLevels_LocalStepClosed
import Definitions.hex_7d.hex_54.Def_Formalism_FilteredPoleLength_LocalDescentLevels_LocalStepDescent
import Definitions.hex_52.hex_d8.Def_Formalism_LogFactorialIndices_LogProductFormula
import Definitions.hex_a9.hex_ae.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_QlenEqZeroOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.T0.thm0Local : @Thm0Local D B P j := by sorry
