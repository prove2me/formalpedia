-- Prove2me | Theorems.hex_43.hex_01.Thm_FD1D_V5_Dynamics_stationary_energy_estimates
-- name    : FD1D.V5.Dynamics.stationary_energy_estimates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:21.653891+00:00
-- url     : https://prove2.me/theorems/430100c8-a05a-56a0-966e-af9eec60e434
-- title:
--   Dynamics: stationary energy estimates
-- statement:
--   The two stationary energy bounds in Proposition 4.4.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Energy.lean#L131-L172
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Energy.lean#L131-L172

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.stationary_energy_estimates
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : 2000 * (L : ℝ) ≤ a)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hμ : (kernel a ha hm).IsStationary μ) :
    μ.expect (fun x => stateRateEnergy a x L) ≤
        1002 / (m : ℝ) ^ 2 ∧
      μ.expect (stateTransportEnergy a) ≤
        501 * a ^ 2 / (m : ℝ) ^ 2 := by sorry
