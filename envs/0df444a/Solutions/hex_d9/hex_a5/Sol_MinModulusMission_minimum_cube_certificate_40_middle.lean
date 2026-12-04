-- Prove2me | solution 1 for MinModulusMission.minimum_cube_certificate_40_middle
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-16T11:10:55.099965+00:00
-- url     : https://prove2.me/submissions/0313efb3-07e6-4855-ab7c-5bd4d5d7f690

import Definitions.hex_1d.hex_e0.Def_MinModulusFiniteCubeCertificate
namespace MinimumCubeFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part40_middle_8 : cert 40 8 = true := by decide +kernel
theorem part40_middle_9 : cert 40 9 = true := by decide +kernel
theorem part40_middle_10 : cert 40 10 = true := by decide +kernel
theorem part40_middle_11 : cert 40 11 = true := by decide +kernel
theorem part40_middle_12 : cert 40 12 = true := by decide +kernel
theorem part40_middle_13 : cert 40 13 = true := by decide +kernel
theorem part40_middle_14 : cert 40 14 = true := by decide +kernel
theorem part40_middle_15 : cert 40 15 = true := by decide +kernel
theorem slice40_middle (b : ℕ) (hlo : 8 ≤ b) (hhi : b < 16) : MinimumCubeFinite.cert 40 b = true := by
  interval_cases b
  · exact part40_middle_8
  · exact part40_middle_9
  · exact part40_middle_10
  · exact part40_middle_11
  · exact part40_middle_12
  · exact part40_middle_13
  · exact part40_middle_14
  · exact part40_middle_15
#print axioms slice40_middle
end MinimumCubeFinite

theorem solution (b : ℕ) (hlo : 8 ≤ b) (hhi : b < 16) : MinimumCubeFinite.cert 40 b = true := by
  exact MinimumCubeFinite.slice40_middle b hlo hhi

#print axioms solution
