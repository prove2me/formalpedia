-- Prove2me | solution 1 for MinModulusMission.minimum_cube_certificate_41_middle
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-16T11:10:57.226892+00:00
-- url     : https://prove2.me/submissions/6544022a-173b-4c5b-979e-e1f653d1467e

import Definitions.hex_1d.hex_e0.Def_MinModulusFiniteCubeCertificate
namespace MinimumCubeFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part41_middle_8 : cert 41 8 = true := by decide +kernel
theorem part41_middle_9 : cert 41 9 = true := by decide +kernel
theorem part41_middle_10 : cert 41 10 = true := by decide +kernel
theorem part41_middle_11 : cert 41 11 = true := by decide +kernel
theorem part41_middle_12 : cert 41 12 = true := by decide +kernel
theorem part41_middle_13 : cert 41 13 = true := by decide +kernel
theorem part41_middle_14 : cert 41 14 = true := by decide +kernel
theorem part41_middle_15 : cert 41 15 = true := by decide +kernel
theorem slice41_middle (b : ℕ) (hlo : 8 ≤ b) (hhi : b < 16) : MinimumCubeFinite.cert 41 b = true := by
  interval_cases b
  · exact part41_middle_8
  · exact part41_middle_9
  · exact part41_middle_10
  · exact part41_middle_11
  · exact part41_middle_12
  · exact part41_middle_13
  · exact part41_middle_14
  · exact part41_middle_15
#print axioms slice41_middle
end MinimumCubeFinite

theorem solution (b : ℕ) (hlo : 8 ≤ b) (hhi : b < 16) : MinimumCubeFinite.cert 41 b = true := by
  exact MinimumCubeFinite.slice41_middle b hlo hhi

#print axioms solution
