-- Prove2me | Theorems.hex_27.hex_58.Thm_FD1D_HierarchicalDynamics_expected_equation_two
-- name    : FD1D.HierarchicalDynamics.expected_equation_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:44.648741+00:00
-- url     : https://prove2.me/theorems/27585e07-a736-53a3-b6ee-8799a74b1955
-- title:
--   Hierarchical Dynamics: expected equation two
-- statement:
--   Expected equation (2), derived pointwise from the concrete policy's
--   hazard-energy telescope.  The sample type may contain data besides the count
--   state, which is useful for time averages and spatial configurations.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L492-L525
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L492-L525

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open Set MeasureTheory
open FD1D.HierarchicalDynamics
variable {L m : ℕ}

theorem FD1D.HierarchicalDynamics.expected_equation_two
    {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω)
    (state : Ω → InventoryState (DyadicNode L) m)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (∑ i : CompleteHaarNode L,
        haarNodeWidth i * μ.expect (fun ω =>
          (stateHaarCoefficient a (state ω) i) ^ 2)) ≤
      2 * a ^ 2 *
        (μ.expect (fun ω => stateHazardEnergy a (state ω) L) -
          1 / (m : ℝ) ^ 2) := by sorry
