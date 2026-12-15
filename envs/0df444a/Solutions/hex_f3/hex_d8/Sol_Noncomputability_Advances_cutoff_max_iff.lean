-- Prove2me | solution 1 for Noncomputability.Advances.cutoff_max_iff
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:07:38.836772+00:00
-- url     : https://prove2.me/submissions/beaacb7a-409b-45ac-aa2f-66141941ef46

import Definitions.hex_28.hex_57.Def_NCChannels
import Definitions.hex_e2.hex_6b.Def_NCModel

/- Manuscript.Window -/
section
/-! # The finite maximum in the blocklength corollary

Lean's index j counts j+1 channel uses. The range therefore contains
exactly the positive physical lengths up to and including l.
-/
namespace Noncomputability.Advances

theorem cutoff_max_iff (T : Channel) (K : ℝ) (l : ℕ) (hl : 0 < l) :
    K < T.Q - ((Finset.range l).image T.c).max'
      ((Finset.nonempty_range_iff.mpr hl.ne').image T.c) ↔
      ∀ j : ℕ, j < l → K < T.Q - T.c j ∧
        K < T.Q - T.q j ∧ K < T.P - T.p j ∧ K < T.C - T.c j := by
  have h := (Finset.nonempty_range_iff.mpr hl.ne').image T.c
  constructor
  · intro hk j hj
    have hj' : T.c j ∈ (Finset.range l).image T.c :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
    have hc := hk.trans_le (sub_le_sub_left (Finset.le_max' _ _ hj') T.Q)
    exact ⟨hc, hc.trans_le (sub_le_sub_left ((T.q_le_p j).trans (T.p_le_c j)) _),
      hc.trans_le (sub_le_sub T.Q_le_P (T.p_le_c j)),
      hc.trans_le (sub_le_sub (T.Q_le_P.trans T.P_le_C) le_rfl)⟩
  · intro hall
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (Finset.max'_mem _ h)
    rw [← he]
    exact (hall j (Finset.mem_range.mp hj)).1

end Noncomputability.Advances
end

open Noncomputability

theorem solution : ∀ (T : Channel) (K : ℝ) (l : ℕ) (hl : 0 < l),
    K < T.Q - ((Finset.range l).image T.c).max'
      ((Finset.nonempty_range_iff.mpr hl.ne').image T.c) ↔
      ∀ j : ℕ, j < l → K < T.Q - T.c j ∧
        K < T.Q - T.q j ∧ K < T.P - T.p j ∧ K < T.C - T.c j :=
  @Noncomputability.Advances.cutoff_max_iff
