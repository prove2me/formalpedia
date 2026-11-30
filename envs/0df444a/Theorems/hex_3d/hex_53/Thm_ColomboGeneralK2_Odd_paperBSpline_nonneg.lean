-- Prove2me | Theorems.hex_3d.hex_53.Thm_ColomboGeneralK2_Odd_paperBSpline_nonneg
-- name    : ColomboGeneralK2.Odd.paperBSpline_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:36:50.40478+00:00
-- url     : https://prove2.me/theorems/3d53fbaf-4b15-5886-a325-10fc82f08276
-- title:
--   Odd: paper BSpline nonneg
-- statement:
--   Entrywise nonnegativity of the paper B-splines.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L761-L765
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L761-L765

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.paperBSpline_nonneg {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m)
    (i : Fin (3 * m - 1)) (y : ℝ) : 0 ≤ paperBSpline D i y := by sorry
