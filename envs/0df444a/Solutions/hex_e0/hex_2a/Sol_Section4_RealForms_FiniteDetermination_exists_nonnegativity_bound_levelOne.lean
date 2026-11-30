-- Prove2me | solution 1 for Section4.RealForms.FiniteDetermination.exists_nonnegativity_bound_levelOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:46:33.542003+00:00
-- url     : https://prove2.me/submissions/81df9a96-e4b8-4e7f-8c17-0ebc7c17046f

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Theorems.hex_a6.hex_52.Thm_Section4_RealForms_FiniteDetermination_exists_initial_coefficient_test_levelOne

set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination
namespace Section4.RealForms.FiniteDetermination
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    ∃ N : ℕ, ∀ f : NormalizedRealModularForm (k : ℤ),
      (∀ n, 1 ≤ n → n ≤ N → 0 ≤ NormalizedRealModularForm.coeff f n) →
        ∀ n, 0 ≤ NormalizedRealModularForm.coeff f n := by
  obtain ⟨N, hN⟩ := exists_initial_coefficient_test_levelOne k hkpos hk4
  exact ⟨N, fun f hinitial ↦ (hN f).mp hinitial⟩
end Section4.RealForms.FiniteDetermination
