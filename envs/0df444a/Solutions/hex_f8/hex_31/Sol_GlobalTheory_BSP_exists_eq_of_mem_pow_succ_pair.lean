-- Prove2me | solution 1 for GlobalTheory.BSP.exists_eq_of_mem_pow_succ_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:38:51.830384+00:00
-- url     : https://prove2.me/submissions/ccf004a9-eb86-42d6-b692-6f08ace4c294

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_83.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Imports
import Definitions.hex_5c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RegularAndBoundedTorsionOfAdicTopologicalBasis
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_6e.hex_67.Thm_GlobalTheory_PowerBound_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BSP
variable {A Q : Type} [CommRing A] [CommRing Q] {i : A →+* Q} {J : Ideal A} {ι : Type}
namespace GlobalTheory.BSP
theorem _root_.solution (a d : A) (n : ℕ) {x : A}
    (hx : x ∈ (Ideal.span {a} ⊔ Ideal.span {d}) ^ (n + 1)) :
    ∃ u : A, ∃ w ∈ (Ideal.span {a} ⊔ Ideal.span {d}) ^ n, x = a ^ (n + 1) * u + d * w := by
  first
  | exact @_root_.GlobalTheory.PowerBound.main
  | exact _root_.GlobalTheory.PowerBound.main
  | (apply _root_.GlobalTheory.PowerBound.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.PowerBound.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.PowerBound.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.PowerBound.main ..)
end GlobalTheory.BSP
