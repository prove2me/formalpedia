-- Prove2me | Theorems.hex_01.hex_91.Thm_ColomboGeneralK2_VandermondeKernel_colomboP4
-- name    : ColomboGeneralK2.VandermondeKernel.colomboP4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:20:42.209064+00:00
-- url     : https://prove2.me/theorems/019118dc-ddad-5286-8223-4248660c8698
-- title:
--   Vandermonde Kernel: colombo P4
-- statement:
--   Characteristic-zero form of `colomboP4_of_weight_ne_zero`, with no
--   remaining weight hypothesis.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ColomboP4.lean#L195-L203
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ColomboP4.lean#L195-L203

import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Definitions.hex_ba.hex_a9.Def_ColomboGeneralK2_ColomboP4
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section

theorem ColomboGeneralK2.VandermondeKernel.colomboP4 [CharZero K] (m : Nat) (x : Fin (2 * m) → K) :
    ColomboGeneralK2.recursivePf m
        (fun i j ↦ (x j - x i) ^ (2 * m + 3)) =
      vandermondeProduct m x *
        (∏ t, binomialWeight (K := K) m t) *
          ColomboGeneralK2.pfFour
            (ColomboGeneralK2.pullbackFinset (m := 2) (rawYpair m x)
              (fun t ↦ (binomialWeight (K := K) m t)⁻¹) Finset.univ) := by sorry
