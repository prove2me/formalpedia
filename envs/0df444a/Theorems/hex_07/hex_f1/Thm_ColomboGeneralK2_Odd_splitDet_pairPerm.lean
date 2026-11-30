-- Prove2me | Theorems.hex_07.hex_f1.Thm_ColomboGeneralK2_Odd_splitDet_pairPerm
-- name    : ColomboGeneralK2.Odd.splitDet_pairPerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:18:26.233749+00:00
-- url     : https://prove2.me/theorems/07f10070-d17e-50dc-ac65-3be8f3ebaf90
-- title:
--   Odd: split Det pair Perm
-- statement:
--   Relabelling the left and right column blocks contributes their two
--   permutation signs separately.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L672-L694
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L672-L694

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section

theorem ColomboGeneralK2.Odd.splitDet_pairPerm {m : Nat} (q : Nat)
    (x : Fin (2 * m) → Real) (a b : Fin m → Real)
    (σ τ : Equiv.Perm (Fin m)) :
    splitDet q x (σ • a) (τ • b) =
      (((σ.sign : Int) : Real) * ((τ.sign : Int) : Real)) *
        splitDet q x a b := by sorry
