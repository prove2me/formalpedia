-- Prove2me | solution 1 for QuaternionicChiralZeno.thm19_axisymmetric_zeno_limit_coeff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:57:18.514309+00:00
-- url     : https://prove2.me/submissions/b85824f2-c1c7-4bed-89f1-813d59250356

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (gp hx hy hz k : Int) :
    let coeff_gz3 := 32 * gp * (32 * gp * gp - 2 * (hx * hx + hy * hy) - 8 * gp * k)
    let rem (gz : Int) := pauliMooreDet gp gp gz hx hy hz k - coeff_gz3 * gz * gz * gz
    -- Verify rem has degree <= 2 in gz by checking its 3rd finite difference vanishes identically!
    rem 3 - 3 * rem 2 + 3 * rem 1 - rem 0 = 0 ∧
    (8 * gp * k = 32 * gp * gp - 2 * (hx * hx + hy * hy) → coeff_gz3 = 0) := by
  refine ⟨?_, ?_⟩
  · simp only [pauliMooreDet, mooreDet3, pauliM00, pauliM11, pauliM22,
      pauliM01, pauliM02, pauliM12, Quat.mul, Quat.conj, Quat.norm2]
    grind
  · intro hk
    have : 32 * gp * gp - 2 * (hx * hx + hy * hy) - 8 * gp * k = 0 := by omega
    grind
