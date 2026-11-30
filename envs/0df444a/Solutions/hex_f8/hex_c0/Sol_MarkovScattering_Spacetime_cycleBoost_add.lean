-- Prove2me | solution 1 for MarkovScattering.Spacetime.cycleBoost_add
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:05:42.902752+00:00
-- url     : https://prove2.me/submissions/9b3e9be3-0323-4b59-a815-4d5afbf18bef

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open scoped BigOperators
open MarkovScattering.Spacetime



theorem solution (s t : ℝ) (z : ℝ × ℝ) :
    cycleBoost (s + t) z = cycleBoost t (cycleBoost s z) := by
  simp only [cycleBoost, Real.cosh_add, Real.sinh_add]
  congr 1 <;> ring
