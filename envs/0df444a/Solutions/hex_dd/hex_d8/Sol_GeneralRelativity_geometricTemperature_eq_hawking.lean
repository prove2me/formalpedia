-- Prove2me | solution 1 for GeneralRelativity.geometricTemperature_eq_hawking
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-11T23:14:55.98543+00:00
-- url     : https://prove2.me/submissions/8ee000c7-e7f5-4d24-a3d4-ec45235cf878

import Mathlib
import Definitions.hex_8e.hex_5e.Def_GeometricThermodynamics
import Definitions.hex_1e.hex_67.Def_GeometricThermodynamicsBHThermo

open GeneralRelativity in
theorem _root_.solution (G hbar kB c M Estar : Real) (hM : M ≠ 0) (hG : G ≠ 0) (hhbar : hbar ≠ 0) (hc : c ≠ 0) (hkB : kB ≠ 0) (hE : Estar = 8 * Real.pi * G * M ^ 2 * kB / (hbar * c)) :
    geometricTemperatureGlobal M c Estar = hawkingTemperature G hbar kB c M := by
  unfold geometricTemperatureGlobal hawkingTemperature
  rw [hE]
  field_simp [hM, hG, hhbar, hc, hkB]
