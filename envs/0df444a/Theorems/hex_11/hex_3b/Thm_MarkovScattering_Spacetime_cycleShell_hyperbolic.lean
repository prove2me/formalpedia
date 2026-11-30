-- Prove2me | Theorems.hex_11.hex_3b.Thm_MarkovScattering_Spacetime_cycleShell_hyperbolic
-- name    : MarkovScattering.Spacetime.cycleShell_hyperbolic
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:06:17.066639+00:00
-- url     : https://prove2.me/theorems/113b3e65-18b6-5139-bf18-64c980f7060f
-- title:
--   Hyperbolic coordinates of the biased-cycle energy and momentum
-- statement:
--   For any cycle with at least three sites and real edge tilt η, the observed pair at any site equals (2 cosh η, 2 sinh η). Its overall scale comes from the specified edge weights.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L171-L174

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open scoped BigOperators
open MarkovScattering.Spacetime

theorem MarkovScattering.Spacetime.cycleShell_hyperbolic (n : ℕ) (hn : 3 ≤ n) (η : ℝ) (x : ZMod n) :
    cycleShell n η x = (2 * Real.cosh η, 2 * Real.sinh η) := by sorry
