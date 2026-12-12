-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.srg_c5_p32_exact_miracle_and_conference_v_ge_9
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:23:48.3919+00:00
-- url     : https://prove2.me/submissions/57bc1e2a-9be9-4d70-8d66-58ef712f6d11

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem solution (v : Int) (hv : 9 ≤ v) :
    (11 * 11 < 5 * 5 * 5) ∧ (9 * v ≤ v * v) ∧ (getConst2 p2_Q_big = -1024) := by
  refine ⟨by decide, ?_, by decide⟩
  exact Int.mul_le_mul_of_nonneg_right hv (by omega)
