-- Prove2me | Theorems.hex_06.hex_58.Thm_MarkovScattering_Spacetime_cycleShell_eq
-- name    : MarkovScattering.Spacetime.cycleShell_eq
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:05:33.791342+00:00
-- url     : https://prove2.me/theorems/0658b89f-d495-5116-9dc8-7ab2b1e4683d
-- title:
--   Explicit energy and momentum readings on a biased cycle
-- statement:
--   Consider a cycle with at least three sites and real tilt η. Read energy as the total outgoing weight and momentum as this energy times the difference of clockwise and counterclockwise transition probabilities. At every site the pair is (exp(η) + exp(−η), exp(η) − exp(−η)).
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L149-L156

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open scoped BigOperators
open MarkovScattering.Spacetime

theorem MarkovScattering.Spacetime.cycleShell_eq (n : ℕ) (hn : 3 ≤ n) (η : ℝ) (x : ZMod n) :
    cycleShell n η x = (Real.exp η + Real.exp (-η), Real.exp η - Real.exp (-η)) := by sorry
