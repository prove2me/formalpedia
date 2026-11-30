-- Prove2me | Theorems.hex_2b.hex_ec.Thm_ReciprocityTheory_ChartRestriction_L1_divBy_iff_mv
-- name    : ReciprocityTheory.ChartRestriction.L1.divBy_iff_mv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T21:42:39.682021+00:00
-- url     : https://prove2.me/theorems/2becbe0f-098a-4aaa-bc60-a2ac8c1e8d96
-- title:
--   L1: div By iff mv
-- statement:
--   The L1 construction uses the div By iff mv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgBasic.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgBasic.lean#L35-L46

import Mathlib
import Definitions.hex_eb.hex_0c.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgDefs
import Definitions.hex_f4.hex_dc.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgBasic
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
variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable {ι : Type}

theorem ReciprocityTheory.ChartRestriction.L1.divBy_iff_mv (x : K) (f : PowerSeries K) : DivBy x f ↔ DivByMv (ι := Unit) x f := by sorry
