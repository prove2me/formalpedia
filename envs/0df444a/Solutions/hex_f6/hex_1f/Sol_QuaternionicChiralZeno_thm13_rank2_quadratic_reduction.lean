-- Prove2me | solution 1 for QuaternionicChiralZeno.thm13_rank2_quadratic_reduction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:55:32.477959+00:00
-- url     : https://prove2.me/submissions/d82d9904-7bc7-4e48-9225-2366cf266591

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2
import Theorems.hex_b6.hex_56.Thm_QuaternionicChiralZeno_thm05_pauli_moore_cubic_exact

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (gx gy hx hy hz k : Int) :
    pauliMooreDet gx gy 0 hx hy hz k =
      32 * gx * gy * (gx * gy * k * k
        - (2 * gx * gy * (gx + gy) - gx * hy * hy - gy * hx * hx) * k
        + 4 * gx * gx * gy * gy
        - gy * (2 * gx + gy) * hx * hx
        - gx * (gx + 2 * gy) * hy * hy
        - (gx - gy) * (gx - gy) * hz * hz
        + 2 * (gx - gy) * hx * hy * hz) := by
  rw [thm05_pauli_moore_cubic_exact]
  simp only [pauliC3, pauliC2, pauliC1, pauliC0]
  grind
