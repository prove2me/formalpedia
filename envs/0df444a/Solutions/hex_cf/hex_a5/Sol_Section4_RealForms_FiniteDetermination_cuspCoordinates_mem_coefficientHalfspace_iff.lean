-- Prove2me | solution 1 for Section4.RealForms.FiniteDetermination.cuspCoordinates_mem_coefficientHalfspace_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:53:57.601856+00:00
-- url     : https://prove2.me/submissions/6450d840-10a2-4773-96e6-b84631a50396

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Theorems.hex_32.hex_79.Thm_Section4_RealForms_EisensteinDecomposition_coeff_eq_eisenstein_add_coordinate


set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination
namespace Section4.RealForms.FiniteDetermination
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (f : NormalizedRealModularForm (k : ℤ)) (n : ℕ) :
    EisensteinDecomposition.cuspCoordinates k hkpos hk4 f ∈
        coefficientHalfspace k hkpos hk4 n ↔
      0 ≤ NormalizedRealModularForm.coeff f n := by
  rw [mem_coefficientHalfspace,
    EisensteinDecomposition.coeff_eq_eisenstein_add_coordinate]
end Section4.RealForms.FiniteDetermination
