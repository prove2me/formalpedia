-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P44.tv_overlap
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:44.960931+00:00
-- url     : https://prove2.me/submissions/4d504fd6-4b66-48bd-b50f-8427e4dc2685

import Definitions.hex_99.hex_42.Def_QAlgorithms_Papers_Independent_Bridge50_P44

open QAlgorithms.Papers.Independent.Bridge50.P44

theorem solution {Z : Type*} (p q : Z → ℝ)
    (hp : IsDiscreteLaw p) (hq : IsDiscreteLaw q) :
    discreteTV p q = 1 - ∑' z, min (p z) (q z) := by
  have hm : Summable (fun z => min (p z) (q z)) :=
    Summable.of_nonneg_of_le (fun z => le_min (hp.1 z) (hq.1 z))
      (fun z => min_le_left _ _) hp.2.1
  have h : ∀ z, |p z - q z| = p z + q z - 2 * min (p z) (q z) := by
    intro z
    rcases le_total (p z) (q z) with hz | hz
    · rw [min_eq_left hz, abs_of_nonpos (sub_nonpos.mpr hz)]
      ring
    · rw [min_eq_right hz, abs_of_nonneg (sub_nonneg.mpr hz)]
      ring
  have hsum := (hp.2.1.hasSum.add hq.2.1.hasSum).sub (hm.hasSum.mul_left 2)
  rw [discreteTV, tsum_congr h, hsum.tsum_eq, hp.2.2, hq.2.2]
  ring
