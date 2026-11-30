-- Prove2me | Theorems.hex_17.hex_92.Thm_ReciprocityTheory_ChartRestriction_G_H1_primeLogSum_log_le
-- name    : ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_log_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:10:55.117686+00:00
-- url     : https://prove2.me/theorems/1792a398-be6e-4783-a4d0-312587a74514
-- title:
--   H1: prime Log Sum log le
-- statement:
--   The H1 construction uses the prime Log Sum log le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/PrimeLogSum.lean#L130-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/PrimeLogSum.lean#L130-L141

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

theorem ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_log_le (p k : ℕ) (hp : 0 < p) (hk : p ≤ 2 ^ k) :
    Real.log (p : ℝ) ≤ (k : ℝ) * Real.log 2 := by sorry
