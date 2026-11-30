-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.expected_hazard_gap_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:18:13.488058+00:00
-- url     : https://prove2.me/submissions/5a183b63-4eec-4d25-a958-ad5d71324587

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_6d.hex_5c.Thm_FD1D_FiniteLaw_expect_mono
import Theorems.hex_21.hex_63.Thm_FD1D_HierarchicalDynamics_stateHazardEnergy_root_le
attribute [local simp] FD1D.FiniteLaw.expect_const



set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open Set MeasureTheory
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω)
    (state : Ω → InventoryState (DyadicNode L) m)
    (a : ℝ) (ha : 0 < a) :
    0 ≤ μ.expect (fun ω => stateHazardEnergy a (state ω) L) -
      1 / (m : ℝ) ^ 2 := by
  have h := μ.expect_mono
    (f := fun _ => 1 / (m : ℝ) ^ 2)
    (g := fun ω => stateHazardEnergy a (state ω) L)
    (fun ω => stateHazardEnergy_root_le a ha (state ω))
  rw [μ.expect_const] at h
  linarith
end FD1D.HierarchicalDynamics
