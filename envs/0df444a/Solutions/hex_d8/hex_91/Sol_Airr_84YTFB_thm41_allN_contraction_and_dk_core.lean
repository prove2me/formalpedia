-- Prove2me | solution 1 for Airr_84YTFB.thm41_allN_contraction_and_dk_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:05:39.510725+00:00
-- url     : https://prove2.me/submissions/97218152-56a3-4d43-9fb2-8fa6d63d2505

theorem solution :
    (∀ L1 L2 C : Nat, L1 ≤ L2 → 2 * (L1 + C) ≤ 2 * (L2 + C)) ∧
    (44040 < 100000 ∧ 5140 < 100000 ∧ 1866 < 100000 ∧ 31693 < 100000 ∧
     93797 < 100000 ∧ 93395 < 100000 ∧ 98605 < 100000) ∧
    (98 * 10166 < 1000000 ∧ 1000000 < 99 * 10166) := by
  refine ⟨?_, by decide, by decide⟩
  intro L1 L2 C h
  exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right h C)
