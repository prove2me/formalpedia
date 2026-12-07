-- Prove2me | solution 1 for IPMJumpLB.eq_12
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T15:43:54.369939+00:00
-- url     : https://prove2.me/submissions/d305726b-e9c2-4260-af70-bfe61451d2e1

import Mathlib
import Definitions.hex_e0.hex_0e.Def_IPMJumpLB_FlowInstance
import Definitions.hex_3c.hex_cf.Def_IPMJumpLB_slack
import Definitions.hex_3a.hex_d3.Def_IPMJumpLB_gap
import Definitions.hex_bb.hex_42.Def_IPMJumpLB_VertexU
import Definitions.hex_de.hex_ca.Def_IPMJumpLB_ArcU
import Definitions.hex_78.hex_fa.Def_IPMJumpLB_nHat
import Definitions.hex_e3.hex_25.Def_IPMJumpLB_unitSSSP
import Definitions.hex_88.hex_97.Def_IPMJumpLB_shortcutOutFlow
import Definitions.hex_1c.hex_92.Def_IPMJumpLB_shortcutDemGap
import Definitions.hex_7a.hex_75.Def_IPMJumpLB_pathGap
import Definitions.hex_a3.hex_13.Def_IPMJumpLB_leafGap

open IPMJumpLB

lemma eq12_sum_arcU (b k : ℕ) (g : ArcU b k → ℝ) :
    ∑ e, g e = ∑ i, g (.fwd i) + ∑ i, g (.bwd i) + ∑ j, g (.scIn j) + ∑ j, g (.scOut j) +
      ∑ i, ∑ t, g (.leafArc i t) + ∑ t, g (.extraLeafArc t) := by
  rw [← (ArcU.equivSum b k).symm.sum_comp]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, add_assoc]
  rfl

lemma eq12_telescope : ∀ (k : ℕ) (g : Fin (k + 1) → ℝ),
    ∑ i : Fin k, (g i.castSucc - g i.succ) = g 0 - g (Fin.last k)
  | 0, g => by simp
  | k + 1, g => by
    have h := eq12_telescope k (fun i => g i.castSucc)
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc] at h ⊢
    rw [h]
    simp

theorem solution (b k : ℕ) (x : VertexU b k → ℝ) (f : ArcU b k → ℝ) :
    gap (unitSSSP b k) x f =
      (2 * (k : ℝ) - ∑ i : Fin k, (x (.path i.castSucc) - x (.path i.succ))) *
          shortcutOutFlow b k f +
        shortcutDemGap b k x f + pathGap b k x f + leafGap b k x f := by
  rw [eq12_telescope k (fun i => x (.path i))]
  unfold gap shortcutOutFlow shortcutDemGap pathGap leafGap
  rw [eq12_sum_arcU, Finset.mul_sum, Finset.sum_add_distrib]
  have hsc : ∀ j : Fin ((b - 2) * k ^ 2),
      slack (unitSSSP b k) x (.scIn j) * f (.scIn j) +
        slack (unitSSSP b k) x (.scOut j) * f (.scOut j) =
      (2 * (k : ℝ) - (x (.path 0) - x (.path (Fin.last k)))) * f (.scOut j) +
        slack (unitSSSP b k) x (.scIn j) * (f (.scIn j) - f (.scOut j)) := by
    intro j
    simp only [slack, unitSSSP]
    ring
  have hsum := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hsc j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  linarith
