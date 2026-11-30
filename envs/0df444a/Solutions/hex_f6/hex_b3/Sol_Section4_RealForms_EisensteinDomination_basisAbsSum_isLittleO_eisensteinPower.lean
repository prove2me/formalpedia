-- Prove2me | solution 1 for Section4.RealForms.EisensteinDomination.basisAbsSum_isLittleO_eisensteinPower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:57:07.211913+00:00
-- url     : https://prove2.me/submissions/d0508f9b-8809-4039-8190-fa7993e1eea4

import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Mathlib.NumberTheory.ModularForms.Bounds
import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Theorems.hex_5c.hex_96.Thm_Section4_RealForms_EisensteinDomination_basisAbsSum_isBigO
import Theorems.hex_dd.hex_26.Thm_Section4_RealForms_EisensteinDomination_cuspGrowth_isLittleO_eisensteinPower

set_option autoImplicit false
open Filter Metric Set Asymptotics
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDomination
namespace Section4.RealForms.EisensteinDomination
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    basisAbsSum k =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (k - 1)) :=
  (basisAbsSum_isBigO k).trans_isLittleO
    (cuspGrowth_isLittleO_eisensteinPower k hkpos hk4)
end Section4.RealForms.EisensteinDomination
