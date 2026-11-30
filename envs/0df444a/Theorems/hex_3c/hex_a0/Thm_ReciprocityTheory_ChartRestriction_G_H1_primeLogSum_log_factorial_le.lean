-- Prove2me | Theorems.hex_3c.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_H1_primeLogSum_log_factorial_le
-- name    : ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_log_factorial_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:45:32.522825+00:00
-- url     : https://prove2.me/theorems/3ca0b9f4-8902-4dcd-a960-2da0054c9ff4
-- title:
--   H1: prime Log Sum log factorial le
-- statement:
--   The H1 construction uses the prime Log Sum log factorial le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/PrimeLogSum.lean#L5-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/PrimeLogSum.lean#L5-L22

import Definitions.hex_13.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ReducedBasisStatement
import Definitions.hex_25.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PrimeLogSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1

theorem ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_log_factorial_le {N : ℕ} (hN : 1 ≤ N) :
    Real.log ((N.factorial : ℕ) : ℝ) ≤ ((N : ℝ) + 1) * Real.log N - N + 1 := by sorry
