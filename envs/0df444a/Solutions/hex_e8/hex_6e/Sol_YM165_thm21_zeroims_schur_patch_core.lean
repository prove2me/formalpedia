-- Prove2me | solution 1 for YM165.thm21_zeroims_schur_patch_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:40:13.288969+00:00
-- url     : https://prove2.me/submissions/993990ca-d68c-4f67-840e-c0013afd2cf2

theorem solution :
    Nat.beq (4 * 13 - 16) (9 * 4) = true ∧
    Nat.beq (19 * 19 - 272) 89 = true ∧
    Nat.beq (4 * 2 - 4) 4 = true ∧
    Nat.beq (7 * 7 - 20) 29 = true :=
  ⟨rfl, rfl, rfl, rfl⟩
