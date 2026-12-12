-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.odd_localiser_pythagorean_commutator_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:39:26.556927+00:00
-- url     : https://prove2.me/submissions/8146d73c-7e37-485d-9686-d2e287347809

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution :
    let d0 : Int := 6
    let d1 : Int := -3
    let d2 : Int := -3
    let K2 : Int := 2
    let mu2 : Int := 1
    d0 + d1 + d2 = 0 ∧
    d0 = 2 * (K2 + mu2) ∧
    d0 + (-d1) + (-d2) = 4 * (K2 + mu2) ∧
    d0 * d0 + d1 * d1 + d2 * d2 = 6 * (K2 + mu2) * (K2 + mu2) := by
  decide
