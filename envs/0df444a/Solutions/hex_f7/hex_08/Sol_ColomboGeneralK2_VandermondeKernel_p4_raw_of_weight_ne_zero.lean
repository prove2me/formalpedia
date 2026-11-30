-- Prove2me | solution 1 for ColomboGeneralK2.VandermondeKernel.p4_raw_of_weight_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:24:57.133985+00:00
-- url     : https://prove2.me/submissions/a8faaf4f-ac79-4b11-995f-203a6f023b27

import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Definitions.hex_ba.hex_a9.Def_ColomboGeneralK2_ColomboP4
import Theorems.hex_36.hex_ce.Thm_ColomboGeneralK2_VandermondeKernel_rawYpair_hcompl
import Theorems.hex_64.hex_c2.Thm_ColomboGeneralK2_p4_complement_reduction


set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section
namespace ColomboGeneralK2.VandermondeKernel
theorem _root_.solution (m : Nat) (x : Fin (2 * m) → K)
    (w : Fin (m + 2) → K) (hw : ∀ t, w t ≠ 0) :
    ColomboGeneralK2.recursivePf m
        (ColomboGeneralK2.pullbackFinset (Xpair m x) w Finset.univ) =
      vandermondeProduct m x * (∏ t, w t) *
        ColomboGeneralK2.pfFour
          (ColomboGeneralK2.pullbackFinset (m := 2) (rawYpair m x)
            (fun t ↦ (w t)⁻¹) Finset.univ) := by
  exact ColomboGeneralK2.p4_complement_reduction
    (Xpair m x) (rawYpair m x) w hw (vandermondeProduct m x)
    (rawYpair_hcompl m x)
end ColomboGeneralK2.VandermondeKernel
