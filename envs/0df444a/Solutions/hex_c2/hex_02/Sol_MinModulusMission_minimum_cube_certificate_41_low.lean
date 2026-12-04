-- Prove2me | solution 1 for MinModulusMission.minimum_cube_certificate_41_low
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-16T11:10:56.517143+00:00
-- url     : https://prove2.me/submissions/fa784451-7a53-4221-b6a3-f82455c46bb6

import Definitions.hex_1d.hex_e0.Def_MinModulusFiniteCubeCertificate
namespace MinimumCubeFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part41_low_0 : cert 41 0 = true := by decide +kernel
theorem part41_low_1 : cert 41 1 = true := by decide +kernel
theorem part41_low_2 : cert 41 2 = true := by decide +kernel
theorem part41_low_3 : cert 41 3 = true := by decide +kernel
theorem part41_low_4 : cert 41 4 = true := by decide +kernel
theorem part41_low_5 : cert 41 5 = true := by decide +kernel
theorem part41_low_6 : cert 41 6 = true := by decide +kernel
theorem part41_low_7 : cert 41 7 = true := by decide +kernel
theorem slice41_low (b : ℕ) (hlo : 0 ≤ b) (hhi : b < 8) : MinimumCubeFinite.cert 41 b = true := by
  interval_cases b
  · exact part41_low_0
  · exact part41_low_1
  · exact part41_low_2
  · exact part41_low_3
  · exact part41_low_4
  · exact part41_low_5
  · exact part41_low_6
  · exact part41_low_7
#print axioms slice41_low
end MinimumCubeFinite

theorem solution (b : ℕ) (hlo : 0 ≤ b) (hhi : b < 8) : MinimumCubeFinite.cert 41 b = true := by
  exact MinimumCubeFinite.slice41_low b hlo hhi

#print axioms solution
