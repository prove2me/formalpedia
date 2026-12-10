-- Prove2me | solution 1 for Airr_8Y0B2W.one_form_dominance_and_closed_walk_plaquettes
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:26:17.841348+00:00
-- url     : https://prove2.me/submissions/32ae1801-81dd-428e-94d7-7870969ca648

theorem solution :
    -- 1-form small-alpha worst-case: 7/3 < 5/2  <=>  14 < 15
    -- 1-form directional isotropy ratio: 28/25 < 5/2  <=>  56 < 125
    -- Exact closed-walk plaquette counts:
    --   D4 l=3: 32 triangles * 6 rooted oriented walks = 192
    --   Z4 l=4: 120 tree walks + 6 squares * 8 rooted oriented walks = 168
    --   FP per-plaquette ratio (8 + m^2)/27 crosses 1 at m^2 = 19 (8 + 19 = 27)
    (7 * 2 < 5 * 3) ∧ (28 * 2 < 5 * 25) ∧
    (32 * 6 = 192) ∧ (120 + 6 * 8 = 168) ∧ (8 + 19 = 27) := by
  decide
