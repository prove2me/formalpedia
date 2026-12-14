-- Prove2me | solution 3 for YM165.thm21_zeroims_schur_patch_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:18:12.201501+00:00
-- url     : https://prove2.me/submissions/cfd22619-1c30-4cd3-9ddf-9f135c658d06


set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    Nat.beq (4 * 13 - 16) (9 * 4) = true ∧
    Nat.beq (19 * 19 - 272) 89 = true ∧
    Nat.beq (4 * 2 - 4) 4 = true ∧
    Nat.beq (7 * 7 - 20) 29 = true := by
  first | rfl | decide
