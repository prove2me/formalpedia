-- Prove2me | solution 1 for CollatNet.Termination.node_totals
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:19.387508+00:00
-- url     : https://prove2.me/submissions/0a4dc8cb-f31f-43ce-ad24-957881c40ff6

import Mathlib
import Definitions.hex_98.hex_98.Def_CollatNet_Termination_Model

open CollatNet.Termination

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Network ι)
    (hX : X.Standing) (p1 p2 : ι → ι → ℝ)
    (hp1 : Clears1 X p1) (hp2 : ClearsBase2 X p1 p2) (i : ι) :
    ∑ j, p2 i j =
      min (∑ j, baseObl2 X p1 i j) (returned2 X p1 i + ∑ k, p2 k i) := by
  have hclaim (j : ι) : 0 ≤ baseObl2 X p1 i j := by
    apply sub_nonneg.mpr
    rw [(hp1 i j).2]
    split
    · exact min_le_left _ _
    · exact le_rfl
  let D := ∑ j, baseObl2 X p1 i j
  let A := returned2 X p1 i + ∑ k, p2 k i
  change ∑ j, p2 i j = min D A
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => hclaim j
  by_cases hz : D = 0
  · have hr : 0 ≤ returned2 X p1 i := by
      unfold returned2
      split
      · rename_i hi
        apply Finset.sum_nonneg
        intro j _
        rw [seized1, if_pos hi]
        exact sub_nonneg.mpr (min_le_left _ _)
      · exact Finset.sum_nonneg fun j _ => hX.2.2.1 i j
    have hA : 0 ≤ A := add_nonneg hr (Finset.sum_nonneg fun k _ => (hp2 k i).1)
    rw [hz, min_eq_left hA]
    apply Finset.sum_eq_zero
    intro j _
    rw [(hp2 i j).2, ratio, if_pos hz, zero_mul, min_eq_right (hclaim j)]
  · calc
      ∑ j, p2 i j = ∑ j, baseObl2 X p1 i j / D * min D A := by
        apply Finset.sum_congr rfl
        intro j _
        rw [(hp2 i j).2, ratio, if_neg hz, mul_min_of_nonneg _ _ (div_nonneg (hclaim j) hD),
          div_mul_cancel₀ _ hz]
      _ = min D A := by
        rw [← Finset.sum_mul, ← Finset.sum_div, div_self hz, one_mul]
