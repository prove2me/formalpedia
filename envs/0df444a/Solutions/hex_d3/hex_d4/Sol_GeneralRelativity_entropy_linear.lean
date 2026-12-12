-- Prove2me | solution 1 for GeneralRelativity.entropy_linear
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-11T23:07:27.480479+00:00
-- url     : https://prove2.me/submissions/54102ffa-7643-4d71-b9bc-f15510adf483

import Mathlib
import Definitions.hex_f5.hex_f0.Def_GeometricThermodynamicsCovariant

open GeneralRelativity in
theorem _root_.solution (F T : Real) (hT : T ≠ 0) :
    Entropy (2 * F) T = 2 * Entropy F T := by
  unfold Entropy
  field_simp [hT]
