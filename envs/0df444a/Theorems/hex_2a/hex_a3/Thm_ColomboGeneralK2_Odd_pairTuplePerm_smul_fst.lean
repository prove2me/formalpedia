-- Prove2me | Theorems.hex_2a.hex_a3.Thm_ColomboGeneralK2_Odd_pairTuplePerm_smul_fst
-- name    : ColomboGeneralK2.Odd.pairTuplePerm_smul_fst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:17.618718+00:00
-- url     : https://prove2.me/theorems/2aa3166c-1463-5d79-a79a-92045cef93c8
-- title:
--   Odd: pair Tuple Perm smul fst
-- statement:
--   The Odd construction uses the pair Tuple Perm smul fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L523-L526
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L523-L526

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

theorem ColomboGeneralK2.Odd.pairTuplePerm_smul_fst {m : Nat}
    (g : Equiv.Perm (Fin m) × Equiv.Perm (Fin m))
    (z : (Fin m → Real) × (Fin m → Real)) :
    (g • z).1 = g.1 • z.1 := by sorry

attribute [defeq] ColomboGeneralK2.Odd.pairTuplePerm_smul_fst
