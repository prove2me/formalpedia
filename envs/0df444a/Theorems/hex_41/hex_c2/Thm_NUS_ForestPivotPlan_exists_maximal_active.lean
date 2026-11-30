-- Prove2me | Theorems.hex_41.hex_c2.Thm_NUS_ForestPivotPlan_exists_maximal_active
-- name    : NUS.ForestPivotPlan.exists_maximal_active
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:37:06.540881+00:00
-- url     : https://prove2.me/theorems/41c25314-30c8-4ea9-9b8e-e953c13766ff
-- title:
--   Forest Pivot Plan: exists maximal active
-- statement:
--   Unless the plan is already terminal, it has an active vertex of maximal rank.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2714-L2730
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2714-L2730

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}

theorem NUS.ForestPivotPlan.exists_maximal_active (plan : ForestPivotPlan st R)
    (hactive : ∃ v, plan.parent v ≠ none) :
    ∃ v y, plan.parent v = some y ∧
      ∀ u z, plan.parent u = some z →
        plan.rank (some u) ≤ plan.rank (some v) := by sorry
