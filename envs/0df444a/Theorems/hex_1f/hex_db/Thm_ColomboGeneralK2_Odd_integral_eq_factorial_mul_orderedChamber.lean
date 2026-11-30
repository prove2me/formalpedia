-- Prove2me | Theorems.hex_1f.hex_db.Thm_ColomboGeneralK2_Odd_integral_eq_factorial_mul_orderedChamber
-- name    : ColomboGeneralK2.Odd.integral_eq_factorial_mul_orderedChamber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:35:29.549783+00:00
-- url     : https://prove2.me/theorems/1fdb1564-60a5-56a3-92d2-05bd212d0152
-- title:
--   Odd: integral eq factorial mul ordered Chamber
-- statement:
--   A permutation-invariant integrable function has full labelled integral
--   equal to `m!` times its integral over the strict ordered chamber.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L213-L236
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L213-L236

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section

theorem ColomboGeneralK2.Odd.integral_eq_factorial_mul_orderedChamber {m : Nat}
    (f : (Fin m → Real) → Real)
    (hf : Integrable f (tupleVolume m))
    (hinv : ∀ (σ : Equiv.Perm (Fin m)) (t : Fin m → Real),
      f (σ • t) = f t) :
    (∫ t, f t ∂tupleVolume m) =
      (Nat.factorial m : Real) *
        ∫ t in orderedChamber m, f t ∂tupleVolume m := by sorry
