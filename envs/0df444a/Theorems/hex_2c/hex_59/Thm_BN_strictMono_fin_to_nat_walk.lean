-- Prove2me | Theorems.hex_2c.hex_59.Thm_BN_strictMono_fin_to_nat_walk
-- name    : BN.strictMono_fin_to_nat_walk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:04.881046+00:00
-- url     : https://prove2.me/theorems/2c59ddaf-b24a-50b5-8de7-c24f99a8f6c9
-- title:
--   BN: strict Mono fin to nat walk
-- statement:
--   The BN construction uses the strict Mono fin to nat walk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L627-L642
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L627-L642

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section

theorem BN.strictMono_fin_to_nat_walk {n : ℕ} {c : Fin (n + 1) → ℕ} (hc : StrictMono c)
    (i : Fin (n + 1)) (d : ℕ) (hd : (i : ℕ) + d < n + 1) :
    c i + d ≤ c ⟨(i : ℕ) + d, hd⟩ := by sorry
