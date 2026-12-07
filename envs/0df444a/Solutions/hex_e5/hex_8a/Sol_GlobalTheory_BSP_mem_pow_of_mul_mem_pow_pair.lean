-- Prove2me | solution 1 for GlobalTheory.BSP.mem_pow_of_mul_mem_pow_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:40:24.165601+00:00
-- url     : https://prove2.me/submissions/69405bd1-c2c0-459c-b8e2-51098375f080

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_83.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Imports
import Definitions.hex_5c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RegularAndBoundedTorsionOfAdicTopologicalBasis
import Theorems.hex_f8.hex_31.Thm_GlobalTheory_BSP_exists_eq_of_mem_pow_succ_pair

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
theorem _root_.solution (a d : A) (N : ℕ) (hd : d ∈ nonZeroDivisors A)
    (hN : ∀ (x : A) (m : ℕ), a ^ m * x ∈ Ideal.span {d} → a ^ N * x ∈ Ideal.span {d}) (n : ℕ) {z : A}
    (hz : d * z ∈ (Ideal.span {a} ⊔ Ideal.span {d}) ^ (n + N + 1)) :
    z ∈ (Ideal.span {a} ⊔ Ideal.span {d}) ^ n := by
  have ha : a ∈ Ideal.span {a} ⊔ Ideal.span {d} := Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)
  obtain ⟨u, w, hw, e⟩ := exists_eq_of_mem_pow_succ_pair a d (n + N) hz
  have h1 : a ^ (n + N + 1) * u ∈ Ideal.span {d} :=
    Ideal.mem_span_singleton'.2 ⟨z - w, by linear_combination e⟩
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 (hN u _ h1)
  have h2 : d * (z - (a ^ n * (a * v) + w)) = 0 := by
    linear_combination e - a ^ n * a * hv
  have h3 := (mem_nonZeroDivisors_iff.1 hd).1 _ h2
  rw [sub_eq_zero.1 h3]
  exact add_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ha _))
    (Ideal.pow_le_pow_right (Nat.le_add_right n N) hw)
end GlobalTheory.BSP
