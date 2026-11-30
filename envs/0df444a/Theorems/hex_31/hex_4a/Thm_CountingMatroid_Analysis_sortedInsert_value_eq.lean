-- Prove2me | Theorems.hex_31.hex_4a.Thm_CountingMatroid_Analysis_sortedInsert_value_eq
-- name    : CountingMatroid.Analysis.sortedInsert_value_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-24T11:59:54.273235+00:00
-- url     : https://prove2.me/theorems/314a3f09-313c-4ca4-b41f-3de4a57dbf59
-- title:
--   The charged insertion scan agrees with ordered insertion on sorted lists
-- statement:
--   Let $v\in\mathbb Q$, and let $l=(x_1,\ldots,x_m)$ be a finite rational list satisfying $x_i\le x_j$ whenever $i<j$. Let $\operatorname{sortedInsert}(v,l)$ be the charged scan that inserts $v$ before the first strictly larger entry, appending it if no such entry is found. Let $\operatorname{insert}_{\le}(v,l)$ insert $v$ before the first entry at least $v$, likewise appending if there is none. The returned lists agree exactly: $$\operatorname{value}(\operatorname{sortedInsert}(v,l))=\operatorname{insert}_{\le}(v,l).$$
-- source:
--   https://github.com/meelgroup/counting-matroid/blob/dd16a4628fdb095c58fe0f3dfd8e353c6e97443c/CountingMatroid/Analysis/SortedInsertValue.lean#L16-L126

import Definitions.hex_23.hex_3c.Def_CountingMatroidSupport_Computation_Charged
import Definitions.hex_88.hex_78.Def_CountingMatroidSupport_Computation_Charged_Extension1
import Definitions.hex_30.hex_6e.Def_CountingMatroidSupport_Computation_Cost
import Definitions.hex_f2.hex_92.Def_CountingMatroidSupport_Computation_Dict
import Definitions.hex_5d.hex_5e.Def_CountingMatroidSupport_Computation_Heap
import Definitions.hex_b3.hex_8b.Def_CountingMatroidSupport_Computation_Machine
import Definitions.hex_8a.hex_b6.Def_CountingMatroidSupport_Computation_Num
import Definitions.hex_5a.hex_35.Def_CountingMatroidSupport_Computation_Queue
import Definitions.hex_e3.hex_9d.Def_CountingMatroidSupport_Computation_Rand
import Definitions.hex_62.hex_f7.Def_CountingMatroidSupport_Computation_Roster
import Definitions.hex_66.hex_af.Def_CountingMatroidSupport_Computation_Slot
import Definitions.hex_63.hex_ed.Def_CountingMatroidSupport_Computation_Space
import Definitions.hex_92.hex_04.Def_CountingMatroidSupport_Computation_Std
import Definitions.hex_b7.hex_23.Def_CountingMatroid_Model_Operations
import Definitions.hex_13.hex_a0.Def_CountingMatroid_Model_Prelude
import Definitions.hex_f0.hex_59.Def_CountingMatroid_Model_Program
import Definitions.hex_30.hex_a5.Def_CountingMatroid_Model_Subroutines
import Lean
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF

/-!
# Value of the charged rational insertion scan

On a sorted list, the charged scan inserts a rational at the same position as
`List.orderedInsert`. The proof first identifies the scan with strict insertion,
then uses sortedness to handle repeated values.
-/

set_option autoImplicit false

namespace CountingMatroid.Analysis
end CountingMatroid.Analysis
open CountingMatroid CountingMatroid.Analysis

theorem CountingMatroid.Analysis.sortedInsert_value_eq (value : ℚ) (sorted : List ℚ)
    (hsorted : sorted.Pairwise (· ≤ ·)) :
    (CountingMatroid.Program.sortedInsert value sorted).val =
      sorted.orderedInsert (· ≤ ·) value := by sorry
