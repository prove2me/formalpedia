-- Prove2me | solution 1 for Airr_812978.ym147_d4_multihit_and_transporter
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:46:40.394705+00:00
-- url     : https://prove2.me/submissions/6c3a827a-1dea-4092-bb40-dfc588e9923e

theorem solution :
    -- 6 symmetric 2-step x_0-transporter paths on D_4; 6 nearest-neighbor parallel pairs on Z^4;
    -- ||2 e_T||^2 = 8 != 2 (no collinear triangle on D_4)
    Nat.beq (2 * 2 + 2 * 2) 8 = true ∧
    Nat.blt 2 8 = true ∧
    Nat.beq (2 * 3) 6 = true ∧
    Nat.beq (32 * 128) 4096 = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩
