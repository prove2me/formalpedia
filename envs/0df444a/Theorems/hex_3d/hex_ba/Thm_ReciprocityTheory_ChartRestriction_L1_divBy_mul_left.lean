-- Prove2me | Theorems.hex_3d.hex_ba.Thm_ReciprocityTheory_ChartRestriction_L1_divBy_mul_left
-- name    : ReciprocityTheory.ChartRestriction.L1.divBy_mul_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T10:50:07.483726+00:00
-- url     : https://prove2.me/theorems/3dba4f13-a0b8-498a-b5af-1be4a0bd9ccf
-- title:
--   L1: div By mul left
-- statement:
--   The L1 construction uses the div By mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgBasic.lean#L134-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgBasic.lean#L134-L136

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

theorem ReciprocityTheory.ChartRestriction.L1.divBy_mul_left {x : K} {f g : PowerSeries K} (hf : IntegralPS f) (hg : DivBy x g) :
    DivBy x (f * g) := by sorry
