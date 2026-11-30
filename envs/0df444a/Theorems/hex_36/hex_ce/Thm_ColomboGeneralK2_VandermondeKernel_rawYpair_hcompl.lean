-- Prove2me | Theorems.hex_36.hex_ce.Thm_ColomboGeneralK2_VandermondeKernel_rawYpair_hcompl
-- name    : ColomboGeneralK2.VandermondeKernel.rawYpair_hcompl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:34:55.888666+00:00
-- url     : https://prove2.me/theorems/36ceb537-c29e-5a3f-870a-d8ad22cf973f
-- title:
--   Vandermonde Kernel: raw Ypair hcompl
-- statement:
--   Row normalization has determinant one, so the same complementary-minor
--   identity holds for the raw coefficient rows, in the same sign convention.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ColomboP4.lean#L127-L135
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ColomboP4.lean#L127-L135

import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Definitions.hex_ba.hex_a9.Def_ColomboGeneralK2_ColomboP4
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section

theorem ColomboGeneralK2.VandermondeKernel.rawYpair_hcompl (m : Nat) (x : Fin (2 * m) → K) :
    ∀ S ∈ (Finset.univ : Finset (Fin (m + 2))).powersetCard m,
      ColomboGeneralK2.selectedPairDetFinset (Xpair m x) S =
        vandermondeProduct m x *
          ColomboGeneralK2.selectedPairDetFinset (m := 2)
            (rawYpair m x) Sᶜ := by sorry
