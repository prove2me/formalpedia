-- Prove2me | solution 1 for Airr_9AJRYP.le_trans_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T11:05:33.936759+00:00
-- url     : https://prove2.me/submissions/2c351e8b-bd99-45b1-b8da-fd8af6185660

theorem solution {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih
