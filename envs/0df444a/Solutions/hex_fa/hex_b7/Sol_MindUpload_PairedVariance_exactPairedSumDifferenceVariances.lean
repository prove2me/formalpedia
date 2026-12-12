-- Prove2me | solution 1 for MindUpload.PairedVariance.exactPairedSumDifferenceVariances
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:48:55.9304+00:00
-- url     : https://prove2.me/submissions/f4795b8f-715b-4eeb-a2bb-3abd907b4dfe

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (A B C D : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (∃ x y u v : ℝ, x^2+y^2=A ∧ u^2+v^2=B ∧
      (x+u)^2+(y+v)^2=C ∧ (x-u)^2+(y-v)^2=D) ↔
    C+D=2*(A+B) ∧ (C-D)^2 ≤ 16*A*B := by
  constructor
  · rintro ⟨x, y, u, v, rfl, rfl, rfl, rfl⟩
    constructor
    · ring
    · linarith only [sq_nonneg (x*v - y*u)]
  · rintro ⟨hsum, hdiff⟩
    rcases ha.eq_or_lt with hA | hA
    · subst A
      have heq : (C - D)^2 = 0 := le_antisymm (by simpa using hdiff) (sq_nonneg _)
      have hcd := sub_eq_zero.mp (sq_eq_zero_iff.mp heq)
      refine ⟨0, 0, Real.sqrt B, 0, ?_, ?_, ?_, ?_⟩ <;>
        linarith [Real.sq_sqrt hb]
    · let x := Real.sqrt A
      have hx : x^2 = A := Real.sq_sqrt ha
      have hxpos : 0 < x := Real.sqrt_pos.2 hA
      let u := (C - D) / (4*x)
      have hu : 4*x*u = C-D :=
        mul_div_cancel₀ _ (mul_pos (by norm_num : (0 : ℝ) < 4) hxpos).ne'
      have hsq : 16*A*u^2 = (C-D)^2 := by
        rw [← hu, ← hx]
        ring
      have hub : u^2 ≤ B := le_of_mul_le_mul_left (hsq.le.trans hdiff)
        (mul_pos (by norm_num : (0 : ℝ) < 16) hA)
      have hv := Real.sq_sqrt (sub_nonneg.mpr hub)
      refine ⟨x, 0, u, Real.sqrt (B-u^2), ?_, ?_, ?_, ?_⟩ <;>
        linarith only [hx, hu, hv, hsum]
