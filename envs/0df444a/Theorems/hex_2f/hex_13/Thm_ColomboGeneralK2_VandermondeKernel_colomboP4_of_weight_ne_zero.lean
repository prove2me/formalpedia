-- Prove2me | Theorems.hex_2f.hex_13.Thm_ColomboGeneralK2_VandermondeKernel_colomboP4_of_weight_ne_zero
-- name    : ColomboGeneralK2.VandermondeKernel.colomboP4_of_weight_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:34:54.232362+00:00
-- url     : https://prove2.me/theorems/2f13712e-ee28-58e5-bf4c-1e7ba7011f6c
-- title:
--   Vandermonde Kernel: colombo P4 of weight ne zero
-- statement:
--   The concrete Colombo P4 identity, conditional only on nonvanishing of the
--   anti-diagonal binomial weights.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ColomboP4.lean#L173-L183
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ColomboP4.lean#L173-L183

import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Definitions.hex_ba.hex_a9.Def_ColomboGeneralK2_ColomboP4
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section

theorem ColomboGeneralK2.VandermondeKernel.colomboP4_of_weight_ne_zero (m : Nat) (x : Fin (2 * m) → K)
    (hw : ∀ t, binomialWeight (K := K) m t ≠ 0) :
    ColomboGeneralK2.recursivePf m
        (fun i j ↦ (x j - x i) ^ (2 * m + 3)) =
      vandermondeProduct m x *
        (∏ t, binomialWeight (K := K) m t) *
          ColomboGeneralK2.pfFour
            (ColomboGeneralK2.pullbackFinset (m := 2) (rawYpair m x)
              (fun t ↦ (binomialWeight (K := K) m t)⁻¹) Finset.univ) := by sorry
