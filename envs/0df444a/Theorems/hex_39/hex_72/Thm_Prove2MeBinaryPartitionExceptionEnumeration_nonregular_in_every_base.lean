-- Prove2me | Theorems.hex_39.hex_72.Thm_Prove2MeBinaryPartitionExceptionEnumeration_nonregular_in_every_base
-- name    : Prove2MeBinaryPartitionExceptionEnumeration.nonregular_in_every_base
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-02T05:07:20.387526+00:00
-- url     : https://prove2.me/theorems/3972edea-ead2-5070-80f2-2e40fd29e99e
-- title:
--   Complete increasing enumeration and nonregularity
-- statement:
--   There is a strictly increasing enumeration f of exactly those n for which the number of partitions of 2n into powers of two is not a sum of three integer squares. For every integer base m≥2, the integer sequence f is not m-regular. [Original source](https://doi.org/10.1007/s00025-023-01966-8) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/sobolewski-ulas-exception-regularity/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/sobolewski-ulas-exception-regularity/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/sobolewski-ulas-exception-regularity/FORMALIZATION.md)
-- source:
--   Sobolewski and Ulas, Conjecture 7.1 on regularity of the three-square exception sequence, https://doi.org/10.1007/s00025-023-01966-8

import Definitions.hex_dd.hex_9c.Def_Prove2MeBinaryPartitionExceptionEnumeration

open Prove2MeBinaryPartitionExceptionEnumeration

open scoped BigOperators

theorem Prove2MeBinaryPartitionExceptionEnumeration.nonregular_in_every_base :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Set.range f=exceptionIndices ∧
      ∀ m : ℕ, 2 ≤ m → ¬ Regular m (fun n => (f n : ℤ)) := by sorry
