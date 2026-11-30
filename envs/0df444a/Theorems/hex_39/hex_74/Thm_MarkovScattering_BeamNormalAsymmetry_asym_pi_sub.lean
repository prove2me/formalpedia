-- Prove2me | Theorems.hex_39.hex_74.Thm_MarkovScattering_BeamNormalAsymmetry_asym_pi_sub
-- name    : MarkovScattering.BeamNormalAsymmetry.asym_pi_sub
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:20:59.60513+00:00
-- url     : https://prove2.me/theorems/3974d702-ee50-56e5-bed7-e179f2a6fab3
-- title:
--   Reflection reverses the leading beam-normal Møller asymmetry
-- statement:
--   For any real mass parameter and polar angle, the specified closed-form asymmetry changes sign on replacing $θ$ with $π-θ$.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/BeamNormalAsymmetry.lean#L113-L114

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
open MarkovScattering.BeamNormalAsymmetry
open Real Filter Topology

theorem MarkovScattering.BeamNormalAsymmetry.asym_pi_sub (κ θ : ℝ) : asym κ (π - θ) = - asym κ θ := by sorry
