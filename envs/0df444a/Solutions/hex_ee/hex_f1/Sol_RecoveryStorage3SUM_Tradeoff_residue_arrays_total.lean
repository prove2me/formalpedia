-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.residue_arrays_total
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:38:13.080158+00:00
-- url     : https://prove2.me/submissions/083d9a36-9882-475f-805b-11f4021a19d0

import Mathlib
set_option autoImplicit false
theorem solution (A : Finset ℤ) (p : ℤ) (hp : 0 < p) (e : ℕ) :
    ∑ u ∈ Finset.Ico 0 p, (∑ a ∈ A.filter (fun a => a % p = u), a ^ e) = ∑ a ∈ A, a ^ e ∧
    ∑ u ∈ Finset.Ico 0 p, ((A.filter (fun a => a % p = u)).card : ℤ) = A.card := by
  have hmaps : ∀ a ∈ A, a % p ∈ Finset.Ico 0 p := fun a _ =>
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg a hp.ne', Int.emod_lt_of_pos a hp⟩
  refine ⟨Finset.sum_fiberwise_of_maps_to hmaps _, ?_⟩
  have := Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℤ))
  simpa using this
