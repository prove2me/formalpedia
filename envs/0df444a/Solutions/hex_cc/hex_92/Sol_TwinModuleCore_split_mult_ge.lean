-- Prove2me | solution 1 for TwinModuleCore.split_mult_ge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:18:44.907609+00:00
-- url     : https://prove2.me/submissions/036fe75e-ab9c-4e2a-8e39-f305f919d1bb

theorem solution (a b : Nat) (hb : 2 ≤ b) (hba : b ≤ a) :
    2 + (b - 2) + (a - b) + (b - 2) + 1 + 1 = a + b := by
  omega
