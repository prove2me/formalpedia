-- Prove2me | Theorems.hex_47.hex_9b.Thm_MarkovScattering_Spacetime_cycleDrift_add
-- name    : MarkovScattering.Spacetime.cycleDrift_add
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:12:06.82463+00:00
-- url     : https://prove2.me/theorems/479be27a-6bce-5ecc-b777-7bfd01d6ff59
-- title:
--   Two tilts compose the biased-cycle drifts by the relativistic velocity law
-- statement:
--   On a cycle with at least three sites, let v(η) be the clockwise probability minus the counterclockwise probability at the chosen site. For all real tilts η and s, v(η+s) equals (v(η)+v(s))/(1+v(η)v(s)).
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L204-L212

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open scoped BigOperators
open MarkovScattering.Spacetime

theorem MarkovScattering.Spacetime.cycleDrift_add (n : ℕ) (hn : 3 ≤ n) (η s : ℝ) (x : ZMod n) :
    cycleDrift n (η + s) x =
      (cycleDrift n η x + cycleDrift n s x) /
        (1 + cycleDrift n η x * cycleDrift n s x) := by sorry
