-- Prove2me | solution 1 for NDLEnergy.kantorovich_interval_quadratic_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T15:01:00.716979+00:00
-- url     : https://prove2.me/submissions/9493f486-32ae-4866-be90-a6ea540c4c33

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy
theorem solution (D d : Int) :
    (D + 1) * d - D - d * d = (D - d) * (d - 1) ∧
      (1 ≤ d → d ≤ D → 0 ≤ (D + 1) * d - D - d * d) := by
  refine ⟨by grind, fun h1 h2 => ?_⟩
  have e : (D + 1) * d - D - d * d = (D - d) * (d - 1) := by grind
  rw [e]; exact Int.mul_nonneg (by omega) (by omega)
