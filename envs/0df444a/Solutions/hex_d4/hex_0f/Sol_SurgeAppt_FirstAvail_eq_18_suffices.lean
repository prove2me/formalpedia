-- Prove2me | solution 1 for SurgeAppt.FirstAvail.eq_18_suffices
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-05T18:54:33.618228+00:00
-- url     : https://prove2.me/submissions/91fd4890-e6fa-44a1-8c6a-dcdc8812cd87

import Mathlib
import Definitions.hex_37.hex_e5.Def_SurgeAppt_FirstAvail_Model

open SurgeAppt SurgeAppt.FirstAvail

/-- The surge term `c_s p_F̄^d β^d` (p. 12): the gap between the upper bound (15) and the lower
bound (16) at `d`. -/
def surge (P : Params) (d : ℕ) : ℝ := P.cs * P.pFbar ^ d * P.β ^ d

/-- The lower bound (16) at `d` is the upper bound (15) minus the surge term. -/
lemma lower_eq_upper_sub_surge (P : Params) (d : ℕ) :
    lower P d = upper P d - surge P d := by
  simp [lower, upper, surge, add_sub_cancel_left]

namespace P2MHole01_770dff62
theorem solution (P : Params) (hP : P.Standing) (d : ℕ) : (0 : ℝ) ≤ surge P d := by
  simp only [Params.Standing] at hP
  obtain ⟨_, _, hcs, _, hpF, hPpF, _, _, _, _, _, _, _, hb0, _⟩ := hP
  have hpb : 0 < P.pFbar := sub_pos.2 hPpF
  have hexp1 : 0 < P.pFbar ^ d := pow_pos hpb d
  have hexp2 : 0 < P.β ^ d := pow_pos hb0 d
  dsimp [surge]
  positivity
end P2MHole01_770dff62

/-- Under the standing assumptions, the surge term is non-negative: `c_s ≥ 0`, `0 < p_F < 1`, `0 < β < 1`. -/
-- riskiest
lemma surge_nonneg (P : Params) (hP : P.Standing) (d : ℕ) : 0 ≤ surge P d := by
  (first | exact P2MHole01_770dff62.solution P hP d | (apply P2MHole01_770dff62.solution <;> assumption))

/-- (17) is (18) minus the non-negative surge term at `d'`. -/
lemma upper_diff_split (P : Params) (d d' : ℕ) :
    upper P d - upper P d' = (upper P d - lower P d') - surge P d' := by
  simp [upper, lower, surge, sub_sub, add_comm]

/-- (19) is (20) minus the non-negative surge term at `d'`. -/
lemma lower_diff_split (P : Params) (d d' : ℕ) :
    lower P d - upper P d' = (lower P d - lower P d') - surge P d' := by
  simp [upper, lower, surge, sub_sub, add_comm]

/-- Proof of Proposition 1, p. 13: for `1 ≤ d < d' ≤ D`, inequality (18) implies inequalities (17),
(19) and (20). -/
theorem solution (P : Params) (hP : P.Standing) (d d' : ℕ) (hd : 1 ≤ d) (hdd' : d < d')
    (hd' : d' ≤ P.D) (h18 : 0 ≥ upper P d - lower P d') :
    0 ≥ upper P d - upper P d' ∧ 0 ≥ lower P d - upper P d' ∧ 0 ≥ lower P d - lower P d' := by
  have h18' : upper P d ≤ lower P d' := by linarith
  have hs' : 0 ≤ surge P d' := surge_nonneg P hP d'
  -- (17):
  have h17 : 0 ≥ upper P d - upper P d' := by
    rw [upper_diff_split P d d']
    linarith [h18, hs']
  -- (20):
  have h20 : lower P d ≤ lower P d' := calc
      lower P d = upper P d - surge P d := lower_eq_upper_sub_surge P d
      _ ≤ lower P d' - surge P d := sub_le_sub_right h18' _
      _ ≤ lower P d' := sub_le_self _ (surge_nonneg P hP d)
  have h20' : 0 ≥ lower P d - lower P d' := sub_nonpos.2 h20
  -- (19):
  refine ⟨h17, ?_, h20'⟩
  rw [lower_diff_split P d d']
  linarith [h20', hs']
