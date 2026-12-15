-- Prove2me | Theorems.hex_33.hex_2e.Thm_SpectralGap_su2_compact_haar
-- name    : SpectralGap.su2_compact_haar
-- status  : Proved
-- author  : @LG
-- created : 2026-12-15T17:11:05.871787+00:00
-- url     : https://prove2.me/theorems/332e2676-9f05-55fb-8e70-5e29b103b752
-- title:
--   Scaffolding — SU(2) compact with Haar probability measure
-- statement:
--   SU(2) is compact and carries a Haar probability measure (reduction R2 H1). Provable scaffolding: compact groups admit a normalized Haar measure.
-- source:
--   https://lefttosolve.com/p/wp-spectral-gap-conjecture ; https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wp-spectral-gap-conjecture.lean

import Mathlib
import Definitions.hex_ee.hex_64.Def_SpectralGap_Defs

namespace SpectralGap
open Filter MeasureTheory
noncomputable section
theorem su2_compact_haar :
    CompactSpace SU2 ∧ ∃ μ : Measure SU2, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ := by sorry
end
end SpectralGap
