-- Prove2me | Theorems.hex_08.hex_80.Thm_MarkovScattering_ParticleRootMass_Classification_colour_orbits
-- name    : MarkovScattering.ParticleRootMass.Classification.colour_orbits
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:27:53.968056+00:00
-- url     : https://prove2.me/theorems/08808308-f005-58fd-89c9-112607a201cc
-- title:
--   Four colour orbits among the D5 doublet ports
-- statement:
--   Two model ports have the same channel precisely when a single allowed colour transposition or the identity sends one to the other.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ParticleRootMassClassification.lean#L39-L39

import Definitions.hex_78.hex_02.Def_MarkovScattering_D5RestClassification

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
open MarkovScattering.ParticleD5 MarkovScattering.ParticleRootMass MarkovScattering.ParticleRootMass.Classification Matrix
noncomputable section

theorem MarkovScattering.ParticleRootMass.Classification.colour_orbits : ∀ x y : Port, channel x.1 = channel y.1 ↔ ∃ k, swapColour k x = y := by sorry
