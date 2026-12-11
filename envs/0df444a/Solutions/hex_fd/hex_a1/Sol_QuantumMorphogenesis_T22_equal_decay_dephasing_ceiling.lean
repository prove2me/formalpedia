-- Prove2me | solution 1 for QuantumMorphogenesis.T22_equal_decay_dephasing_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:23:10.678873+00:00
-- url     : https://prove2.me/submissions/e8427039-5c28-4702-89aa-27ea4ea297cd

theorem solution (gz S gp : Int) (_hgz : 0 ≤ gz) (hS : 0 ≤ S)
    (hgp : S ≤ gz + 2 * gp) :
    S * S ≤ (gz + 2 * gp) * (gz + 2 * gp) := by
  have h1 : S * S ≤ (gz + 2 * gp) * S := Int.mul_le_mul_of_nonneg_right hgp hS
  have h2 : (gz + 2 * gp) * S ≤ (gz + 2 * gp) * (gz + 2 * gp) :=
    Int.mul_le_mul_of_nonneg_left hgp (by omega)
  omega
