-- Prove2me | Theorems.hex_17.hex_cf.Thm_ColomboGeneralK2_Odd_paper_rightFactor_eq_zero
-- name    : ColomboGeneralK2.Odd.paper_rightFactor_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:56:02.518867+00:00
-- url     : https://prove2.me/theorems/17cf0a0a-365f-52b3-b724-9db362c8f83b
-- title:
--   Odd: paper right Factor eq zero
-- statement:
--   Right Marsden factors vanish for rows strictly above the right support
--   but not past the root knot.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L836-L861
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L836-L861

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

theorem ColomboGeneralK2.Odd.paper_rightFactor_eq_zero {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m) (j : Fin m)
    {i : Fin (3 * m - 1)} (hi1 : (D.beta j : Nat) < (i : Nat))
    (hi2 : (i : Nat) ≤ (D.beta j : Nat) + (m - 2)) :
    (∏ h : Fin (m - 2), (D.openKnot (D.slideIndex i h) - D.u j)) = 0 := by sorry
