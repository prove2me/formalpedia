-- Prove2me | Theorems.hex_23.hex_ff.Thm_ReciprocityTheory_ChartRestriction_L1_wpDen_map
-- name    : ReciprocityTheory.ChartRestriction.L1.wpDen_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T10:48:45.952343+00:00
-- url     : https://prove2.me/theorems/23ff03a3-f405-526a-9ee5-d21f867e632d
-- title:
--   L1: wp Den map
-- statement:
--   The L1 construction uses the wp Den map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/CoeffOneSubstOfConstantCoeffEqZero.lean#L153-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/CoeffOneSubstOfConstantCoeffEqZero.lean#L153-L157

import Mathlib
import Definitions.hex_eb.hex_0c.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgDefs
import Definitions.hex_83.hex_08.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_CoeffOneSubstOfConstantCoeffEqZero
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
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
variable {K L : Type} [Field K] [Field L] (φ : K →+* L) (g2 g3 : K)

theorem ReciprocityTheory.ChartRestriction.L1.wpDen_map : PowerSeries.map φ (wpDen g2 g3) = wpDen (φ g2) (φ g3) := by sorry
