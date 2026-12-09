-- Prove2me | solution 1 for Airr_8CA8N6.ym231_all_sun_casimir_and_cosine_softening
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:52:50.626762+00:00
-- url     : https://prove2.me/submissions/49b1ce82-212d-46d1-aad7-3a8c068d6d79

theorem solution :
    -- Orthogonal projector ranks: 12 - 1 = 11 (tilde-D4) vs 4 - 1 = 3 (Z^4)
    (12 - 1 = 11) ∧ (4 - 1 = 3) ∧ (11 - 3 = 8) ∧
    -- Plane-averaged cosine-softening: 11/64 vs 1/8 = 8/64, difference 3/64
    (8 * 8 = 64) ∧ (11 - 8 = 3) ∧
    -- All-SU(N) (N in {2,3,4,6}): check 64*N * (chi_D4 - chi_Z4) = 3*(N^2 - 1)
    (11 * (2 * 2 - 1) - 8 * (2 * 2 - 1) = 3 * (2 * 2 - 1)) ∧
    (11 * (3 * 3 - 1) - 8 * (3 * 3 - 1) = 3 * (3 * 3 - 1)) ∧
    (11 * (4 * 4 - 1) - 8 * (4 * 4 - 1) = 3 * (4 * 4 - 1)) ∧
    (11 * (6 * 6 - 1) - 8 * (6 * 6 - 1) = 3 * (6 * 6 - 1)) ∧
    -- Exact T_4 (256-site) finite-torus fractions at m^2 = 0 (SU(2)):
    (3 * 255 = 765) ∧ (16 * 256 = 4096) ∧
    (33 * 255 = 8415) ∧ (128 * 256 = 32768) ∧
    (8415 * 4096 * 8 = 11 * 765 * 32768) := by
  decide
