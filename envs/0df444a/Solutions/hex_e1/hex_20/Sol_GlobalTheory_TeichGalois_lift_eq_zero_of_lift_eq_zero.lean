-- Prove2me | solution 1 for GlobalTheory.TeichGalois.lift_eq_zero_of_lift_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:21:07.33585+00:00
-- url     : https://prove2.me/submissions/46177d39-6521-4c83-8d7b-560d729aaf93

import Mathlib
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
import Definitions.hex_32.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FbarExistsComplexAutCompEq
import Theorems.hex_d1.hex_b7.Thm_GlobalTheory_TeichGalois_exists_common_exponent
import Theorems.hex_3c.hex_f3.Thm_GlobalTheory_TeichGalois_isPrimitiveRoot_map
import Theorems.hex_29.hex_cc.Thm_GlobalTheory_TeichGalois_lift_apply_eq_sum
import Theorems.hex_f2.hex_41.Thm_GlobalTheory_TeichGalois_map_zero_eq_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.TeichGalois
variable {g : ℕ} [Fact g.Prime]
theorem solution (t t' : Formalism.CyclotomicNorms.Fbar g →* ℂ)
    (ht : ∀ x y : Formalism.CyclotomicNorms.Fbar g, x ≠ 0 → y ≠ 0 → t x = t y → x = y)
    (ht' : ∀ x y : Formalism.CyclotomicNorms.Fbar g, x ≠ 0 → y ≠ 0 → t' x = t' y → x = y)
    (f : MonoidAlgebra ℤ (Formalism.CyclotomicNorms.Fbar g)) (h : MonoidAlgebra.lift ℤ ℂ (Formalism.CyclotomicNorms.Fbar g) t' f = 0) :
    MonoidAlgebra.lift ℤ ℂ (Formalism.CyclotomicNorms.Fbar g) t f = 0 := by
  classical
  set s := f.coeff.support.filter (· ≠ 0) with hs
  obtain ⟨m, hmc, hpow⟩ := exists_common_exponent s (fun x hx => (Finset.mem_filter.1 hx).2)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (Fact.out : g.Prime).ne_one (Nat.coprime_zero_right _ |>.1 hmc)
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  haveI : NeZero m := ⟨hm0⟩
  haveI : NeZero (m : Formalism.CyclotomicNorms.Fbar g) := ⟨by
    rw [Ne, CharP.cast_eq_zero_iff (Formalism.CyclotomicNorms.Fbar g) g]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).1 hmc⟩
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (cyclotomic m (Formalism.CyclotomicNorms.Fbar g))
    (degree_cyclotomic_pos m _ hm).ne'
  have hu : IsPrimitiveRoot u m := isRoot_cyclotomic_iff.1 hu
  have hk : ∀ x ∈ s, ∃ i : ℕ, u ^ i = x := fun x hx => by
    obtain ⟨i, -, hi⟩ := hu.eq_pow_of_pow_eq_one (hpow x hx)
    exact ⟨i, hi⟩
  choose! k hk using hk
  let P : ℤ[X] := ∑ x ∈ s, C (f.coeff x) * X ^ (k x)
  have heval : ∀ τ : Formalism.CyclotomicNorms.Fbar g →* ℂ, τ 0 = 0 →
      MonoidAlgebra.lift ℤ ℂ (Formalism.CyclotomicNorms.Fbar g) τ f = aeval (τ u) P := by
    intro τ hτ
    rw [lift_apply_eq_sum, ← Finset.sum_filter_of_ne (p := (· ≠ 0)) (fun x _ hx h0 => hx (by rw [h0, hτ, mul_zero]))]
    simp only [P, map_sum, map_mul, aeval_C, map_pow, aeval_X, algebraMap_int_eq, eq_intCast, map_intCast]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← map_pow, hk x hx]
  have hζ := isPrimitiveRoot_map t ht hm hu
  have hζ' := isPrimitiveRoot_map t' ht' hm hu
  have h1 : aeval (t' u) P = 0 := by rw [← heval t' (map_zero_eq_zero t' ht'), h]
  have hdvd : minpoly ℤ (t' u) ∣ P := minpoly.isIntegrallyClosed_dvd (hζ'.isIntegral hm) h1
  rw [← cyclotomic_eq_minpoly hζ' hm, cyclotomic_eq_minpoly hζ hm] at hdvd
  rw [heval t (map_zero_eq_zero t ht)]
  exact aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval ℤ (t u))
