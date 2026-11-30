-- Prove2me | Theorems.hex_43.hex_87.Thm_FD1D_V5_TreePolicy_imbalance_eq_local
-- name    : FD1D.V5.TreePolicy.imbalance_eq_local
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:37:45.931895+00:00
-- url     : https://prove2.me/theorems/43874b02-8817-44c2-8fd0-eab3d4df5e21
-- title:
--   Tree Policy: imbalance eq local
-- statement:
--   The Tree Policy construction uses the imbalance eq local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/TreePolicy.lean#L447-L455
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/TreePolicy.lean#L447-L455

import Definitions.hex_a0.hex_65.Def_FD1D_V5_LocalBellman
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreePolicy
noncomputable section
open LocalPolicy
variable {L m : ℕ}

theorem FD1D.V5.TreePolicy.imbalance_eq_local (I : AggregatedInventory L m)
    (a : ℝ) (d : ℕ) (v : DyadicNode d) :
    imbalance I a d v =
      bias a (intervalMass d v) (rate I a d v)
        (I.count (d + 1) (leftChild v))
        (I.count (d + 1) (rightChild v)) := by sorry
