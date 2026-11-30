-- Prove2me | Theorems.hex_07.hex_06.Thm_ColomboGeneralK2_VandermondeKernel_binomialWeight_ne_zero
-- name    : ColomboGeneralK2.VandermondeKernel.binomialWeight_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:35:18.779989+00:00
-- url     : https://prove2.me/theorems/0706297e-ae4c-4b39-bd75-a40ac8bb98e8
-- title:
--   Vandermonde Kernel: binomial Weight ne zero
-- statement:
--   In characteristic zero every relevant binomial coefficient, hence every
--   anti-diagonal weight, is nonzero.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ColomboP4.lean#L187-L191
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ColomboP4.lean#L187-L191

import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Definitions.hex_ba.hex_a9.Def_ColomboGeneralK2_ColomboP4
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section

theorem ColomboGeneralK2.VandermondeKernel.binomialWeight_ne_zero [CharZero K] (m : Nat) (t : Fin (m + 2)) :
    binomialWeight (K := K) m t ≠ 0 := by sorry
