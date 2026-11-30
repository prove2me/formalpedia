-- Prove2me | Theorems.hex_2e.hex_b1.Thm_FD1D_V5_TreeSymmetry_stationary_lawInvariant
-- name    : FD1D.V5.TreeSymmetry.stationary_lawInvariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:27.590758+00:00
-- url     : https://prove2.me/theorems/2eb1d16a-b3bf-4c54-ba58-03ac5893cdb9
-- title:
--   Tree Symmetry: stationary law Invariant
-- statement:
--   The Tree Symmetry construction uses the stationary law Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L450-L458
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L450-L458

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}

theorem FD1D.V5.TreeSymmetry.stationary_lawInvariant
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    {μ : FiniteLaw (InventoryState (DyadicNode L) m)}
    (hμ : (Dynamics.kernel (L := L) (m := m) a ha hm).IsStationary μ) :
    FiniteKernel.LawInvariant μ (inventorySwap hdL v) := by sorry
