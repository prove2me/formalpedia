-- Prove2me | solution 1 for Airr_8Q9A9K.mul_c_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:22:00.866808+00:00
-- url     : https://prove2.me/submissions/5936798e-bc0e-4b94-ad40-c4ab16a2dc4a

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K

open Airr_8Q9A9K

theorem solution (c u : Int) : (c * u) * (c * u) = (c * c) * (u * u) := by
  rw [Int.mul_assoc, ← Int.mul_assoc u c u, Int.mul_comm u c, Int.mul_assoc, Int.mul_assoc]
