-- Prove2me | solution 1 for PauliWeylQuantumRicci.k4_schur_quartic_bernstein
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:15:20.45989+00:00
-- url     : https://prove2.me/submissions/15a1f306-6a8f-4edc-b17d-9c4038d6089d

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution (p q : Int) :
    k4SchurQuartic p q =
    105 * ((q - p) * (q - p) * (q - p) * (q - p)) +
    154 * p * ((q - p) * (q - p) * (q - p)) +
    140 * (p * p) * ((q - p) * (q - p)) +
    48 * (p * p * p) * (q - p) +
    32 * (p * p * p * p) := by
  unfold k4SchurQuartic
  grind
