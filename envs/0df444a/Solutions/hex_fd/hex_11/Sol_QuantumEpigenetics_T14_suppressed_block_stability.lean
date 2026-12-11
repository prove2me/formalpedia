-- Prove2me | solution 1 for QuantumEpigenetics.T14_suppressed_block_stability
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:02:22.115266+00:00
-- url     : https://prove2.me/submissions/756eb297-3557-4126-b2ca-82f9272cbf7d

theorem solution (p q tr2 rdel : Int)
    (htan : p + q - tr2 = rdel) (hgt : q < p) :
    (2 * q - tr2) - rdel < 0 ∧ (2 * q - tr2) - rdel = -(p - q) := by
  refine ⟨by omega, by omega⟩
