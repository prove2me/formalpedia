-- Prove2me | Theorems.hex_31.hex_6f.Thm_MarkovScattering_BeamNormalAsymmetry_G_zero
-- name    : MarkovScattering.BeamNormalAsymmetry.G_zero
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T05:59:00.63995+00:00
-- url     : https://prove2.me/theorems/316fcfdc-fc28-5724-9275-4e409e796737
-- title:
--   Massless coefficient of the Møller beam-normal asymmetry
-- statement:
--   At each centre-of-mass scattering angle strictly between zero and π, the quoted leading-order electron–electron beam-normal asymmetry, after removing its mass-to-momentum prefactor, has value h(θ)/2 at κ = 0. Here κ is the squared electron mass divided by squared beam momentum and h is the specified high-energy angular function.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/BeamNormalAsymmetry.lean#L155-L183

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
open MarkovScattering.BeamNormalAsymmetry
open Real Filter Topology

theorem MarkovScattering.BeamNormalAsymmetry.G_zero {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) : G 0 θ = h θ / 2 := by sorry
