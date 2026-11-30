-- Prove2me | solution 1 for ColomboGeneralK2.VandermondeKernel.pfFour_pullback_normalizedYpair_eq_rawYpair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:45:31.259451+00:00
-- url     : https://prove2.me/submissions/3cb0c6de-aaf2-4b7a-a72c-bde130a89507

import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Definitions.hex_ba.hex_a9.Def_ColomboGeneralK2_ColomboP4
import Theorems.hex_3d.hex_8d.Thm_ColomboGeneralK2_VandermondeKernel_selectedPairDetFinset_normalizedYpair_eq_rawYpair
import Theorems.hex_2a.hex_5d.Thm_ColomboGeneralK2_recursivePf_pullback_fin
import Theorems.hex_45.hex_79.Thm_ColomboGeneralK2_recursivePf_two_eq_pfFour


set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section
namespace ColomboGeneralK2.VandermondeKernel
theorem _root_.solution (m : Nat)
    (x : Fin (2 * m) → K) (w : Fin (m + 2) → K) :
    ColomboGeneralK2.pfFour
        (ColomboGeneralK2.pullbackFinset (m := 2) (normalizedYpair m x) w
          Finset.univ) =
      ColomboGeneralK2.pfFour
        (ColomboGeneralK2.pullbackFinset (m := 2) (rawYpair m x) w
          Finset.univ) := by
  rw [← ColomboGeneralK2.recursivePf_two_eq_pfFour,
    ← ColomboGeneralK2.recursivePf_two_eq_pfFour,
    ColomboGeneralK2.recursivePf_pullback_fin,
    ColomboGeneralK2.recursivePf_pullback_fin]
  apply Finset.sum_congr rfl
  intro S hS
  rw [selectedPairDetFinset_normalizedYpair_eq_rawYpair]
end ColomboGeneralK2.VandermondeKernel
