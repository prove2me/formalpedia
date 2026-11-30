-- Prove2me | Theorems.hex_41.hex_d1.Thm_ColomboGeneralK2_Odd_perm_prefix_cross
-- name    : ColomboGeneralK2.Odd.perm_prefix_cross
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:27.441133+00:00
-- url     : https://prove2.me/theorems/41d1d0b8-4096-57b9-8281-c20f7d4f4b04
-- title:
--   Odd: perm prefix cross
-- statement:
--   A permutation of a finite ordinal sends some element of a prefix across
--   the prefix's upper boundary.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L286-L299
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L286-L299

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.perm_prefix_cross {k : Nat} (σ : Equiv.Perm (Fin k)) (t : Fin k) :
    ∃ i : Fin k, i ≤ t ∧ t ≤ σ i := by sorry
