-- Prove2me | Theorems.hex_2e.hex_f9.Thm_ColomboGeneralK2_Odd_integral_pairWedge_eraseFirstPartnerRows
-- name    : ColomboGeneralK2.Odd.integral_pairWedge_eraseFirstPartnerRows
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:47.013136+00:00
-- url     : https://prove2.me/theorems/2ef9175f-8456-558a-bd04-50873676bc0f
-- title:
--   Odd: integral pair Wedge erase First Partner Rows
-- statement:
--   The moment matrix of an owner-row deletion is the corresponding
--   submatrix of the original moment matrix.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L224-L233
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L224-L233

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Definitions.hex_62.hex_ea.Def_ColomboGeneralK2_OddDeBruijnIntegral
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X] (mu : Measure X)

theorem ColomboGeneralK2.Odd.integral_pairWedge_eraseFirstPartnerRows {n : Nat}
    (Z : X → Fin (2 * (n + 1)) → Fin 2 → Real)
    (k : Fin (2 * n + 1)) :
    (fun i j ↦ ∫ x, pairWedge (eraseFirstPartnerRows Z k) x i j ∂mu) =
      Matrix.submatrix
        ((fun i j ↦ ∫ x, pairWedge Z x i j ∂mu) :
          Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) Real)
        (fun i ↦ Fin.succ (k.succAbove i))
        (fun j ↦ Fin.succ (k.succAbove j)) := by sorry
