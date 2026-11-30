-- Prove2me | Theorems.hex_12.hex_17.Thm_FD1D_HierarchicalDynamics_concrete_transport_equation_three
-- name    : FD1D.HierarchicalDynamics.concrete_transport_equation_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:04:29.937803+00:00
-- url     : https://prove2.me/theorems/12172448-6b6e-4e7c-ba97-41b6a9fd0594
-- title:
--   Hierarchical Dynamics: concrete transport equation three
-- statement:
--   Concrete equation (3) for an arbitrary finite sample space and state
--   projection.  Callers supply only the pointwise cost comparison and the
--   law-level separated-or-odd `hsym` condition; equation (2) is discharged
--   internally by `expected_equation_two`.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L547-L579
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L547-L579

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

theorem FD1D.HierarchicalDynamics.concrete_transport_equation_three
    {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω)
    (state : Ω → InventoryState (DyadicNode L) m)
    (cost : Ω → ℝ)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (hcost : ∀ ω, cost ω ≤ 1 / ((2 ^ L : ℕ) : ℝ) +
      cdfTransportArea
        (haarCombination (haarNodeLeft (L := L))
          (haarNodeWidth (L := L))
          (stateHaarCoefficient a (state ω))))
    (hsym : ∀ i j : CompleteHaarNode L, i ≠ j →
      IntervalsSeparated (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) i j ∨
        μ.OddSymmetry (fun ω =>
          stateHaarCoefficient a (state ω) i *
            stateHaarCoefficient a (state ω) j)) :
    μ.expect cost ≤ 1 / ((2 ^ L : ℕ) : ℝ) +
      a / Real.sqrt 6 *
        Real.sqrt
          (μ.expect (fun ω => stateHazardEnergy a (state ω) L) -
            1 / (m : ℝ) ^ 2) := by sorry
