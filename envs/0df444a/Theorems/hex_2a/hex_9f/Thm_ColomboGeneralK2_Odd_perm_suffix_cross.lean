-- Prove2me | Theorems.hex_2a.hex_9f.Thm_ColomboGeneralK2_Odd_perm_suffix_cross
-- name    : ColomboGeneralK2.Odd.perm_suffix_cross
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:34.245147+00:00
-- url     : https://prove2.me/theorems/2a9fa07e-bb3b-5326-bde5-e5d9c1550e75
-- title:
--   Odd: perm suffix cross
-- statement:
--   The suffix form of `perm_prefix_cross`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L302-L305
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L302-L305

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.perm_suffix_cross {k : Nat} (σ : Equiv.Perm (Fin k)) (t : Fin k) :
    ∃ i : Fin k, t ≤ i ∧ σ i ≤ t := by sorry
