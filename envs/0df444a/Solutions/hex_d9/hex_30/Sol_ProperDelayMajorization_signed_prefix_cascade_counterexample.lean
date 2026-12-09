-- Prove2me | solution 1 for ProperDelayMajorization.signed_prefix_cascade_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:21:58.803453+00:00
-- url     : https://prove2.me/submissions/6941afbb-e41d-4996-820c-2e6b7463afc2

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution :
    let spr : List Int := [6, 2]
    let twoS : List Int := [4, 4]
    WeakMaj 2 twoS spr ∧
    prefixSum 2 twoS = prefixSum 2 spr ∧
    prefixSum 1 twoS < prefixSum 1 spr := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    match r with
    | 0 => simp [prefixSum]
    | 1 => simp [prefixSum]
    | 2 => simp [prefixSum]
    | r + 3 => omega
  · simp [prefixSum]
  · simp [prefixSum]
