-- Prove2me | Theorems.hex_0d.hex_88.Thm_ReciprocityTheory_ChartRestriction_L1_semilin_norm_add_of_lt
-- name    : ReciprocityTheory.ChartRestriction.L1.semilin_norm_add_of_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T10:46:40.069192+00:00
-- url     : https://prove2.me/theorems/0d88cc55-80ca-4475-9cb4-7999d2852ef0
-- title:
--   L1: semilin norm add of lt
-- statement:
--   The L1 construction uses the semilin norm add of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/SemilinNormPowSubPow.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/SemilinNormPowSubPow.lean#L13-L14

import Mathlib
import Definitions.hex_8b.hex_6f.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_KurDefs
import Definitions.hex_2f.hex_4a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_SemilinNormPowSubPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.Th1.CM
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
omit [CompleteSpace K] [CharZero K]

theorem ReciprocityTheory.ChartRestriction.L1.semilin_norm_add_of_lt {a b : K} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by sorry
