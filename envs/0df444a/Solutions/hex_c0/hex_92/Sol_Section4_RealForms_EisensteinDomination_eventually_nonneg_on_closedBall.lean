-- Prove2me | solution 1 for Section4.RealForms.EisensteinDomination.eventually_nonneg_on_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:14:50.898953+00:00
-- url     : https://prove2.me/submissions/4f6aa34b-296b-43e8-84ba-7c5116b220f4

import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Mathlib.NumberTheory.ModularForms.Bounds
import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Theorems.hex_b2.hex_df.Thm_Section4_RealForms_EisensteinDomination_eventually_radius_mul_basisAbsSum_le_eisensteinCoeff
import Theorems.hex_23.hex_99.Thm_Section4_RealForms_EisensteinDomination_abs_coeffContinuous_le_eisensteinCoeff_of_mem_closedBall

set_option autoImplicit false
open Filter Metric Set Asymptotics
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDomination
namespace Section4.RealForms.EisensteinDomination
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (R : ℝ) (hR : 0 ≤ R) :
    ∀ᶠ n in atTop, ∀ v : RealCuspForm.Coordinates.Space (k : ℤ),
      v ∈ closedBall 0 R →
        0 ≤ EisensteinDecomposition.eisensteinCoeff k hkpos hk4 n +
          RealCuspForm.Coordinates.coeffContinuous n v := by
  filter_upwards
    [eventually_radius_mul_basisAbsSum_le_eisensteinCoeff k hkpos hk4 R hR]
      with n hn
  intro v hv
  have habs := abs_coeffContinuous_le_eisensteinCoeff_of_mem_closedBall
    k hkpos hk4 R n hn v hv
  linarith [neg_le_of_abs_le habs]
end Section4.RealForms.EisensteinDomination
