-- Prove2me | Theorems.hex_21.hex_45.Thm_HsVirial_spanning_not_nbcBad_isIndependent
-- name    : HsVirial.spanning_not_nbcBad_isIndependent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:27.400443+00:00
-- url     : https://prove2.me/theorems/2145ee58-1832-5070-acca-c9d310082ab4
-- title:
--   Hs Virial: spanning not nbc Bad is Independent
-- statement:
--   The Hs Virial construction uses the spanning not nbc Bad is Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L321-L349
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L321-L349

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Definitions.hex_e0.hex_b0.Def_NBCMatroid
set_option autoImplicit true
open HsVirial
open Set
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]

theorem HsVirial.spanning_not_nbcBad_isIndependent {M : Matroid α} {A : Finset α}
    (hA : A ∈ spanningSubsets M) (hbad : ¬IsNBCBad M A) :
    M.Indep (A : Set α) := by sorry
