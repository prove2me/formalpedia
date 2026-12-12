-- Prove2me | solution 1 for ConvexBodyAffineGeometry.list_cauchy_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:44:57.608347+00:00
-- url     : https://prove2.me/submissions/242d332a-73be-4555-832c-b513658d1d2e

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_62.hex_c4.Thm_ConvexBodyAffineGeometry_sq_nonneg

open ConvexBodyAffineGeometry

theorem solution :
    ∀ (cs : List Int), (sumL cs) ^ 2 ≤ (cs.length : Int) * sumSqL cs
  | [] => by simp [sumL, sumSqL]
  | c :: cs => by
    have ih := solution cs
    simp only [sumL, sumSqL, List.length_cons]
    have hlen : ((cs.length + 1 : Nat) : Int) = (cs.length : Int) + 1 := by omega
    rw [hlen]
    have hdiff :
        ((cs.length : Int) + 1) * (c ^ 2 + sumSqL cs) - (c + sumL cs) ^ 2
          = ((cs.length : Int) * sumSqL cs - (sumL cs) ^ 2)
            + ((cs.length : Int) * c ^ 2 - 2 * c * sumL cs + sumSqL cs) := by
      grind
    have hquad : 0 ≤ (cs.length : Int) * c ^ 2 - 2 * c * sumL cs + sumSqL cs := by
      clear ih hdiff hlen
      induction cs with
      | nil => simp [sumL, sumSqL]
      | cons y ys ihy =>
        simp only [sumL, sumSqL, List.length_cons]
        have hly : ((ys.length + 1 : Nat) : Int) = (ys.length : Int) + 1 := by omega
        rw [hly]
        have hstep :
            ((ys.length : Int) + 1) * c ^ 2 - 2 * c * (y + sumL ys) + (y ^ 2 + sumSqL ys)
              = (c - y) ^ 2 + ((ys.length : Int) * c ^ 2 - 2 * c * sumL ys + sumSqL ys) := by
          grind
        have hsq := sq_nonneg (c - y)
        omega
    omega
