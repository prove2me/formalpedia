-- Prove2me | Theorems.hex_06.hex_2e.Thm_FD1D_HierarchicalDynamics_kernel_expected_nodePotentialChange
-- name    : FD1D.HierarchicalDynamics.kernel_expected_nodePotentialChange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:59:40.007742+00:00
-- url     : https://prove2.me/theorems/062effbe-b4f6-4bbf-bd1a-8a6eafdfd97b
-- title:
--   Hierarchical Dynamics: kernel expected node Potential Change
-- statement:
--   The Hierarchical Dynamics construction uses the kernel expected node Potential Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L550-L617
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L550-L617

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}

theorem FD1D.HierarchicalDynamics.kernel_expected_nodePotentialChange
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    ∑ y, kernel a ha hm x y *
        (harmonicPotential a
            ((aggregatedInventory y).count d v) -
          harmonicPotential a
            ((aggregatedInventory x).count d v)) =
      expectedNodePotentialChange a
        ((aggregatedInventory x).count d v)
        (nodeMass d v)
        (HierarchicalPolicy.deletionMass
          (aggregatedInventory x) a d v) := by sorry
