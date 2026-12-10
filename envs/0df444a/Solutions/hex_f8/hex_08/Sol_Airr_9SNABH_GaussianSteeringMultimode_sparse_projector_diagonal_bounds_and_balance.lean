-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.sparse_projector_diagonal_bounds_and_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:26:45.265392+00:00
-- url     : https://prove2.me/submissions/c8cb22ee-323a-45e0-b99c-60aa2e04ea11

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution (k p q m : Int)
    (hk : 2 ≤ k) (hp : 0 < p) (_hq : 0 < q) (_hm : 1 ≤ m) :
    let den := 2 * q + (k - 1) * p
    -- (a) Pair diagonal strictly > 1/2 for all p, q > 0
    (den < 2 * q + k * p) ∧
    -- (b) Apex diagonal > 1/2 iff (k-1)*p < 2*q
    (den < 4 * q ↔ (k - 1) * p < 2 * q) ∧
    -- (c) Universal rational choice alpha = 1/k (p = 1, q = k^2) satisfies (k-1)*1 < 2*k^2
    ((k - 1) * 1 < 2 * (k * k)) ∧
    -- (d) Exact equal-share balance at alpha^2 = 2/k (p = 2, q = k):
    --     (2*k + k*2) * (2*k - 1) = k * (2*(2*k + (k-1)*2))  and  2*k*(2*k - 1) = k*(2*k + (k-1)*2)
    ((2 * k + k * 2) * (2 * k - 1) = k * (2 * (2 * k + (k - 1) * 2)) ∧
     (2 * k) * (2 * k - 1) = k * (2 * k + (k - 1) * 2)) ∧
    -- (e) Exact-Q equal-share family k = 2*m^2: (1/m)^2 = 2/(2*m^2)
    (1 * (2 * (m * m)) = 2 * (m * m)) := by
  intro den
  refine ⟨?_, ?_, ?_, ?_, Int.one_mul _⟩
  · -- (a) 2q + (k-1)p < 2q + k*p <-> 0 < p
    have h1 : (k - 1) * p = k * p - p := by rw [Int.sub_mul, Int.one_mul]
    omega
  · -- (b) 2q + (k-1)p < 4q <-> (k-1)p < 2q
    omega
  · -- (c) k - 1 < 2 k^2 for k >= 2
    have hsq : 2 * k ≤ k * k := Int.mul_le_mul_of_nonneg_right hk (by omega)
    omega
  · -- (d) Exact balance at p = 2, q = k
    have hden : 2 * k + (k - 1) * 2 = 2 * (2 * k - 1) := by omega
    rw [hden]
    constructor
    · have hL : (2 * k + k * 2) = 4 * k := by omega
      rw [hL]
      have h1 : 4 * k * (2 * k - 1) = k * (2 * (2 * (2 * k - 1))) := by
        rw [Int.mul_comm 4 k, Int.mul_assoc]
        have : 4 * (2 * k - 1) = 2 * (2 * (2 * k - 1)) := by omega
        rw [this]
      exact h1
    · rw [← Int.mul_assoc, Int.mul_comm 2 k, Int.mul_assoc]
