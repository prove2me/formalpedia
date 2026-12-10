-- Prove2me | solution 1 for YM200.thm3_six_pattern_exact_affine_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:09:53.537709+00:00
-- url     : https://prove2.me/submissions/8e298dff-66cc-4f3d-a63c-b0b758575c40

theorem solution :
    (96 + 48 + 192 + 384 = 24 * 30) /\
    (384 + 48 + 96 + 96 = 96 + 24 * 22) /\
    (160 + 16 = 96 + 48 + 32) /\
    (24 * 30 = 24 * 22 + 24 * 8) /\
    (48 + 16 = 64) /\
    (64 * 3 = 24 * 8) :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl))))
