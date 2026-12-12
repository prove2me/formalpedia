-- Prove2me | solution 1 for NonlocalBochnerDaviesD4MinimalHealing.d3_qutrit_parabolic_mul_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:06:56.961892+00:00
-- url     : https://prove2.me/submissions/a2e24891-0025-4eaa-9010-fc5fbe85880f

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem solution (A B : Mat3) (hA : inP3 A) (hB : inP3 B) :
    inP3 (Mat3.mul A B) := by
  rcases hA with ⟨hA20, hA21⟩
  rcases hB with ⟨hB20, hB21⟩
  simp only [inP3, Mat3.mul, hA20, hA21, hB20, hB21, ZI.add, ZI.mul, ZI.zero]
  exact ⟨by grind, by grind⟩
