-- Prove2me | Theorems.hex_44.hex_22.Thm_QseriesFormalization_Ch01_partitionCount_fortyfour
-- name    : QseriesFormalization.Ch01.partitionCount_fortyfour
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-23T08:40:57.699981+00:00
-- url     : https://prove2.me/theorems/4422e2ec-6100-46a1-a4f2-743f1c4c8798
-- title:
--   $p(44)=75175$
-- statement:
--   The number of partitions of $44$ (ways of writing $44$ as an unordered sum of positive integers) is $75175$:
--   $$p(44)=75175.$$
--   This is a finite numerical check of the partition function from Chapter 1 (a single value, not a general theorem).
-- source:
--   Lean formalization (Xiang Huang) of Hei-Chi Chan, An Invitation to q-Series: From Jacobi's Triple Product Identity to Ramanujan's "Most Beautiful Identity" (World Scientific, 2011), Chapter 1. Lean source: https://github.com/xiangyazi24/invitation-to-qseries-lean/blob/5df34b280b6a9c4a68ab09105b4e5d3c7bbe88d1/QseriesFormalization/Chapter01_PartitionCount44.lean#L47 (header match only; ported to Lean v4.33.1 / Mathlib 0df444a; proof adapted for this upload)

import Definitions.hex_bf.hex_b9.Def_QseriesFormalization_DefCoreQSeries
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib

/-! # Chapter 1 — `partitionCount 44 = 75175`

Proof: `Ch01.partitionCountRec_eq_partitionCount` (Euler's pentagonal recurrence,
proved in `Chapter01` from Euler's identity and the pentagonal number theorem)
reduces the claim to evaluating the computable recurrence `partitionCountRec 44`.
-/

open QseriesFormalization
open QseriesFormalization.Ch01

theorem QseriesFormalization.Ch01.partitionCount_fortyfour : partitionCount 44 = 75175 := by sorry
