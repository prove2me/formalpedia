-- Prove2me | solution 1 for DemandResponse.SecondBest.c1hat_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:28:03.300628+00:00
-- url     : https://prove2.me/submissions/c5e67e81-90c0-4e09-afed-e7870c2cade0

import Mathlib
import Definitions.hex_52.hex_ba.Def_DemandResponse_SecondBest_Hamiltonian

open DemandResponse.SecondBest

theorem solution {N d : ℕ} (P : Params N d) (z : ℝ) :
    c1 P (ahat P z) = (1 / 2) * muBar P * min (negp z) P.Amax ^ 2 ∧
      (∑ i, ahat P z i) = muBar P * min (negp z) P.Amax := by
  constructor
  · unfold c1 ahat muBar
    rw [Finset.mul_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (P.hμ i).ne'
    field_simp
  · unfold ahat muBar
    rw [Finset.sum_mul]
