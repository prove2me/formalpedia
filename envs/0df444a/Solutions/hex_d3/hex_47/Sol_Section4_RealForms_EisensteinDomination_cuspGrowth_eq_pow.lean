-- Prove2me | solution 1 for Section4.RealForms.EisensteinDomination.cuspGrowth_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:52:09.571745+00:00
-- url     : https://prove2.me/submissions/06ff0118-e4e0-41c1-b0bf-8abecd1c02e7

import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Mathlib.NumberTheory.ModularForms.Bounds
import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination

set_option autoImplicit false
open Filter Metric Set Asymptotics
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDomination
namespace Section4.RealForms.EisensteinDomination
theorem _root_.solution (k : ℕ) (hk4 : k % 4 = 0) (n : ℕ) :
    cuspGrowth k n = (n : ℝ) ^ (k / 2) := by
  have hk2 : 2 ∣ k := by omega
  change (n : ℝ) ^ ((k : ℝ) / 2) = (n : ℝ) ^ (k / 2)
  have hhalf : (k : ℝ) / 2 = ((k / 2 : ℕ) : ℝ) := by
    apply (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).2
    norm_cast
    omega
  rw [hhalf, Real.rpow_natCast]
end Section4.RealForms.EisensteinDomination
