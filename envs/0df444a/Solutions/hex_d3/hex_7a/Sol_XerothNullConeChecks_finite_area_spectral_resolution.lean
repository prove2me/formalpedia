-- Prove2me | solution 1 for XerothNullConeChecks.finite_area_spectral_resolution
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:40:03.226119+00:00
-- url     : https://prove2.me/submissions/709b080e-0b37-4f73-a119-4f8cb901a864

import Mathlib

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H) (hA : A.IsSymmetric) :
    ∃ (s : Fin (Module.finrank ℂ H) → ℝ)
      (e : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H),
      (∀ i, Module.End.HasEigenvector A (s i : ℂ) (e i)) ∧
      (∀ z : ℂ, Module.End.HasEigenvalue A z → ∃ i, (s i : ℂ) = z) := by
  refine ⟨hA.eigenvalues rfl, hA.eigenvectorBasis rfl,
    hA.hasEigenvector_eigenvectorBasis rfl, ?_⟩
  exact fun _ hz => hA.exists_eigenvalues_eq rfl hz
#print axioms solution
