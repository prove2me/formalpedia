-- Prove2me | solution 1 for GlobalTheory.PolAdjoint.exists_wedge
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T09:55:00.84698+00:00
-- url     : https://prove2.me/submissions/9e4ce6c3-69da-4c6f-becf-839ccfd1ac0f

import Mathlib

noncomputable section
open NumberField
open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj

theorem solution {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (X Y : M →ₗ[R] R) :
    ∃ Λ : ⋀[R]^2 M →ₗ[R] R, ∀ c d, Λ (exteriorPower.ιMulti R 2 ![c, d]) = X c * Y d - X d * Y c := by
  let f0 : MultilinearMap R (fun _ : Fin 2 => M) R :=
    (MultilinearMap.mkPiAlgebra R (Fin 2) R).compLinearMap (fun i => ![X, Y] i)
  refine ⟨exteriorPower.alternatingMapLinearEquiv (MultilinearMap.alternatization f0), fun c d => ?_⟩
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, MultilinearMap.alternatization_apply]
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hu, Finset.sum_pair (by decide)]
  simp [f0, Fin.prod_univ_two, Equiv.Perm.sign_swap']
  ring
