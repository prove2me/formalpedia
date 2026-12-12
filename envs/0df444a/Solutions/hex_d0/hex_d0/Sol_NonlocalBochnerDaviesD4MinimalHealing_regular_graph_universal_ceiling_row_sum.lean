-- Prove2me | solution 1 for NonlocalBochnerDaviesD4MinimalHealing.regular_graph_universal_ceiling_row_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:03:46.785254+00:00
-- url     : https://prove2.me/submissions/99452659-6e9e-4cd4-8cc4-5c62105a3255

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X
import Theorems.hex_14.hex_3e.Thm_NonlocalBochnerDaviesD4MinimalHealing_mul_nonneg_int

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem solution (r T d : Int) (hd : d > 0) :
    d * (4 + 2 * (r - 1) + T) + d * (2 * (r - 1) - 4 * T)
      - 4 * d * (r - 1 - T) - 4 * (d - 1) = T * d + 4 ∧
    (T = 0 → d * (4 + 2 * (r - 1)) + d * (2 * (r - 1))
      - 4 * d * (r - 1) - 4 * (d - 1) = 4) ∧
    (T ≥ 0 → T * d + 4 > 0) := by
  refine ⟨by grind, ?_, ?_⟩
  · intro hT; subst hT; grind
  · intro hT
    have hTd : 0 ≤ T * d := mul_nonneg_int hT (by omega)
    omega
