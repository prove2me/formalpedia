-- Prove2me | solution 1 for Section4.RealForms.EisensteinDomination.basisCoeff_isBigO
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:52:58.246506+00:00
-- url     : https://prove2.me/submissions/70cc42ff-3ceb-405a-9e18-bd030a942b95

import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Mathlib.NumberTheory.ModularForms.Bounds
import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Theorems.hex_c0.hex_3d.Thm_Section4_RealForms_EisensteinDomination_cuspCoeff_isBigO

set_option autoImplicit false
open Filter Metric Set Asymptotics
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDomination
namespace Section4.RealForms.EisensteinDomination
theorem _root_.solution (k : ℕ)
    (i : Fin (RealCuspForm.Coordinates.dimension (k : ℤ))) :
    basisCoeff k i =O[atTop] cuspGrowth k := by
  change (fun n ↦ RealCuspForm.coeff
    (RealCuspForm.Coordinates.toForm (k : ℤ) (Pi.single i 1)) n) =O[atTop] cuspGrowth k
  exact cuspCoeff_isBigO k
    (RealCuspForm.Coordinates.toForm (k : ℤ) (Pi.single i 1))
end Section4.RealForms.EisensteinDomination
