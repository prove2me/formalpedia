-- Prove2me | solution 1 for BsdTrackCGU31DivisibilityThm
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:47:55.327377+00:00
-- url     : https://prove2.me/submissions/bedd02af-4676-4aa4-92d7-a5b95c809146

set_option autoImplicit false

theorem solution (vanishes nonOrd : Prop) :
    (vanishes -> nonOrd) -> (vanishes -> nonOrd) := by
  intro h
  exact h
