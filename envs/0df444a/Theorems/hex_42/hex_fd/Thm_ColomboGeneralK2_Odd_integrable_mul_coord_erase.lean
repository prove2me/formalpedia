-- Prove2me | Theorems.hex_42.hex_fd.Thm_ColomboGeneralK2_Odd_integrable_mul_coord_erase
-- name    : ColomboGeneralK2.Odd.integrable_mul_coord_erase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:26:59.625676+00:00
-- url     : https://prove2.me/theorems/42fd0a97-ad5f-5d6a-b378-e1209a50c872
-- title:
--   Odd: integrable mul coord erase
-- statement:
--   Integrable version of `integral_mul_coord_erase`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L64-L81
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L64-L81

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Definitions.hex_62.hex_ea.Def_ColomboGeneralK2_OddDeBruijnIntegral
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X] (mu : Measure X)

theorem ColomboGeneralK2.Odd.integrable_mul_coord_erase {n : Nat} (h : Fin (n + 1))
    [SigmaFinite mu]
    {f : X → Real} {g : (Fin n → X) → Real}
    (hf : Integrable f mu)
    (hg : Integrable g (Measure.pi fun _ : Fin n ↦ mu)) :
    Integrable
      (fun t : Fin (n + 1) → X ↦
        f (t h) * g (fun q ↦ t (h.succAbove q)))
      (Measure.pi fun _ : Fin (n + 1) ↦ mu) := by sorry
