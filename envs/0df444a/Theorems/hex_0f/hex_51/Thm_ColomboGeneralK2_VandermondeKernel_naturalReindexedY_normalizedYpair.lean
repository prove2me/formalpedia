-- Prove2me | Theorems.hex_0f.hex_51.Thm_ColomboGeneralK2_VandermondeKernel_naturalReindexedY_normalizedYpair
-- name    : ColomboGeneralK2.VandermondeKernel.naturalReindexedY_normalizedYpair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:34:09.409621+00:00
-- url     : https://prove2.me/theorems/0f515489-d0e8-5a50-b772-bc72bfd87b20
-- title:
--   Vandermonde Kernel: natural Reindexed Y normalized Ypair
-- statement:
--   The same reindexing identifies the concrete normalized kernel pairs with
--   the literal natural low/high normalized kernel matrix.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ColomboP4.lean#L67-L89
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ColomboP4.lean#L67-L89

import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Definitions.hex_ba.hex_a9.Def_ColomboGeneralK2_ColomboP4
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section

theorem ColomboGeneralK2.VandermondeKernel.naturalReindexedY_normalizedYpair (m : Nat)
    (x : Fin (2 * m) → K) :
    ColomboGeneralK2.naturalReindexedY (normalizedYpair m x) =
      naturalNormalizedKernelMatrix m x := by sorry
