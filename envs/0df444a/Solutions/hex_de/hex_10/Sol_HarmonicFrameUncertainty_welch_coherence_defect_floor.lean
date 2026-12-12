-- Prove2me | solution 1 for HarmonicFrameUncertainty.welch_coherence_defect_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:43:35.882778+00:00
-- url     : https://prove2.me/submissions/f921938b-3837-4d7f-a5d9-fa626eb20278

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution (d M F deltaTF mu2 : Int)
    (hd : 0 ≤ d)
    (hF : d * F = M * M + d * deltaTF)
    (hmu : F - M ≤ M * (M - 1) * mu2) :
    M * (M - d) + d * deltaTF ≤ d * (M * (M - 1) * mu2) := by
  have h1 := Int.mul_le_mul_of_nonneg_left hmu hd
  rw [Int.mul_sub, hF] at h1
  have h2 : M * M - d * M = M * (M - d) := by
    rw [Int.mul_sub, Int.mul_comm d M]
  omega
