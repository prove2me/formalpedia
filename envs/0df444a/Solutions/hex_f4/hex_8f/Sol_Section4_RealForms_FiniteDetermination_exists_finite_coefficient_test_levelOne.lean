-- Prove2me | solution 1 for Section4.RealForms.FiniteDetermination.exists_finite_coefficient_test_levelOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:47:37.07239+00:00
-- url     : https://prove2.me/submissions/6adcd238-ccb5-4f2e-ad99-045e833158b0

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Theorems.hex_cf.hex_a5.Thm_Section4_RealForms_FiniteDetermination_cuspCoordinates_mem_coefficientHalfspace_iff
import Theorems.hex_3e.hex_e4.Thm_Section4_RealForms_FiniteDetermination_cuspCoordinates_mem_nonnegativeCoordinates_iff
import Theorems.hex_76.hex_cb.Thm_Section4_RealForms_FiniteDetermination_exists_bounded_finite_convex_polytope

set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination
namespace Section4.RealForms.FiniteDetermination
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    ∃ A : Finset ℕ,
      (∀ n ∈ A, 0 < n) ∧
      ∀ f : NormalizedRealModularForm (k : ℤ),
        ((∀ n ∈ A, 0 ≤ NormalizedRealModularForm.coeff f n) ↔
          ∀ n, 0 ≤ NormalizedRealModularForm.coeff f n) := by
  obtain ⟨A, hApos, _, _, _, hAfull⟩ :=
    exists_bounded_finite_convex_polytope k hkpos hk4
  refine ⟨A, hApos, ?_⟩
  intro f
  constructor
  · intro hfinite
    apply (cuspCoordinates_mem_nonnegativeCoordinates_iff k hkpos hk4 f).mp
    rw [← hAfull, mem_finiteNonnegativeCoordinates]
    intro n hn
    rw [cuspCoordinates_mem_coefficientHalfspace_iff]
    exact hfinite n hn
  · intro hall n _
    exact hall n
end Section4.RealForms.FiniteDetermination
