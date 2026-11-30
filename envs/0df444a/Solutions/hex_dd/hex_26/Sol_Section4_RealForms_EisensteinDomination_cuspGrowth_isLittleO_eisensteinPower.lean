-- Prove2me | solution 1 for Section4.RealForms.EisensteinDomination.cuspGrowth_isLittleO_eisensteinPower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:53:43.72881+00:00
-- url     : https://prove2.me/submissions/5c46506a-5087-4b5c-8176-a6770f36cffa

import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Mathlib.NumberTheory.ModularForms.Bounds
import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Theorems.hex_d3.hex_47.Thm_Section4_RealForms_EisensteinDomination_cuspGrowth_eq_pow
import Theorems.hex_1f.hex_3b.Thm_Section4_RealForms_EisensteinDomination_half_nat_lt_sub_one

set_option autoImplicit false
open Filter Metric Set Asymptotics
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDomination
namespace Section4.RealForms.EisensteinDomination
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    cuspGrowth k =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (k - 1)) := by
  have hreal : (fun x : ℝ ↦ x ^ (k / 2)) =o[atTop] (fun x : ℝ ↦ x ^ (k - 1)) :=
    Asymptotics.isLittleO_pow_pow_atTop_of_lt (half_nat_lt_sub_one k hkpos hk4)
  have hnat := hreal.comp_tendsto tendsto_natCast_atTop_atTop
  change (fun n : ℕ ↦ (n : ℝ) ^ (k / 2)) =o[atTop]
    (fun n : ℕ ↦ (n : ℝ) ^ (k - 1)) at hnat
  rw [show cuspGrowth k = (fun n : ℕ ↦ (n : ℝ) ^ (k / 2)) by
    funext n
    exact cuspGrowth_eq_pow k hk4 n]
  exact hnat
end Section4.RealForms.EisensteinDomination
