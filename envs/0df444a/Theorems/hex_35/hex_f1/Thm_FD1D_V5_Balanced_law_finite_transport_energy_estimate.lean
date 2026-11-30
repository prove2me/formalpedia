-- Prove2me | Theorems.hex_35.hex_f1.Thm_FD1D_V5_Balanced_law_finite_transport_energy_estimate
-- name    : FD1D.V5.Balanced.law_finite_transport_energy_estimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:49:32.247056+00:00
-- url     : https://prove2.me/theorems/35f1d1b9-c958-5fe3-b896-072132d90ad6
-- title:
--   Balanced: law finite transport energy estimate
-- statement:
--   The maximizer law has the stationary-strength transport bound for every horizon.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Balanced.lean#L315-L325
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Balanced.lean#L315-L325

import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_a6.hex_38.Def_FD1D_V5_Balanced
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Balanced
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Balanced.law_finite_transport_energy_estimate
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : 2000 * (L : ℝ) ≤ a)
    (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        ((Dynamics.kernel a ha hm).iterate t (law L m a)).expect
          (Dynamics.stateTransportEnergy a)) / (T : ℝ) ≤
      501 * a ^ 2 / (m : ℝ) ^ 2 := by sorry
