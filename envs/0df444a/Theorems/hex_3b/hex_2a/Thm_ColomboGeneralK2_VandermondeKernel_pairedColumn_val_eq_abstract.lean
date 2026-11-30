-- Prove2me | Theorems.hex_3b.hex_2a.Thm_ColomboGeneralK2_VandermondeKernel_pairedColumn_val_eq_abstract
-- name    : ColomboGeneralK2.VandermondeKernel.pairedColumn_val_eq_abstract
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:30:44.791068+00:00
-- url     : https://prove2.me/theorems/3b2a2f7c-c8ee-51bf-9fbb-6865efbedb06
-- title:
--   Vandermonde Kernel: paired Column val eq abstract
-- statement:
--   The concrete anti-diagonal column formula agrees, value by value, with
--   the equivalence used by the abstract natural-power shuffle.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ColomboP4.lean#L25-L38
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ColomboP4.lean#L25-L38

import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Definitions.hex_ba.hex_a9.Def_ColomboGeneralK2_ColomboP4
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section

theorem ColomboGeneralK2.VandermondeKernel.pairedColumn_val_eq_abstract (m : Nat) (t : Fin (m + 2))
    (side : Fin 2) :
    (pairedColumn m t side : Nat) =
      (ColomboGeneralK2.antiDiagonalPairEquiv (m + 2) (t, side) : Nat) := by sorry
