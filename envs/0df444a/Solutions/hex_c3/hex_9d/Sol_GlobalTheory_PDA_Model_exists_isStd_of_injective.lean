-- Prove2me | solution 1 for GlobalTheory.PDA.Model.exists_isStd_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:31:24.628566+00:00
-- url     : https://prove2.me/submissions/e0284fd2-7536-4db6-b791-445c5922a299

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_83.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsStdOfInjective
import Theorems.hex_5c.hex_44.Thm_GlobalTheory_PDA_PDPoly_algebraMap_mem_ext
import Theorems.hex_2b.hex_5f.Thm_GlobalTheory_PDA_PDPoly_e_one_mem_ext
import Theorems.hex_b8.hex_34.Thm_GlobalTheory_PDA_PDPoly_e_one_pow
import Theorems.hex_92.hex_14.Thm_GlobalTheory_PDA_PDPoly_e_succ_mem_aug
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers TensorProduct
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Model
variable {B : Type} [CommRing B] {J : Ideal B}
namespace GlobalTheory.PDA.Model
theorem _root_.solution (K : Type) [CommRing K] [Algebra ℚ K] [Algebra B K]
    (hK : Function.Injective (algebraMap B K)) (Q : PDPoly B) (δ : DividedPowers J) :
    ∃ η : DividedPowers (Q.ext J), Q.IsStd δ η := by
  classical
  haveI : Module.Free B Q.P := Module.Free.of_basis Q.e
  let f : Q.P →+* K ⊗[B] Q.P := (Algebra.TensorProduct.includeRight (R := B) (A := K) (B := Q.P)).toRingHom
  have hf : Function.Injective f := Algebra.TensorProduct.includeRight_injective hK
  letI : Algebra ℚ (K ⊗[B] Q.P) := ((algebraMap K (K ⊗[B] Q.P)).comp (algebraMap ℚ K)).toAlgebra
  have keyC : ∀ (n : ℕ) (x y : K ⊗[B] Q.P), (n.factorial : K ⊗[B] Q.P) * x = n.factorial * y → x = y :=
    fun n x y h ↦ (IsUnit.natCast_factorial_of_algebra (A := K ⊗[B] Q.P) ℚ n).mul_left_cancel h
  have key : ∀ (n : ℕ) (x y : Q.P), (n.factorial : Q.P) * x = n.factorial * y → x = y :=
    fun n x y h ↦ hf (keyC n _ _ (by simpa using congrArg f h))
  let κ : DividedPowers ((Q.ext J).map f) := RatAlgebra.dividedPowers _
  have hmem : ∀ (n : ℕ) {x : Q.P} (_ : x ∈ Q.ext J), ∃ (y : Q.P) (_ : n ≠ 0 → y ∈ Q.ext J),
      f y = κ.dpow n (f x) := by
    intro n x hx
    have hs : Q.ext J = Ideal.span (algebraMap B Q.P '' J ∪ Set.range fun n : ℕ ↦ Q.e (n + 1)) := by
      rw [Ideal.span_union]; rfl
    have hx' := hx
    rw [hs] at hx'
    revert n
    refine Submodule.span_induction (p := fun x _ ↦ ∀ n, ∃ (y : Q.P) (_ : n ≠ 0 → y ∈ Q.ext J),
      f y = κ.dpow n (f x)) ?_ ?_ ?_ ?_ hx'
    · rintro _ (⟨j, hj, rfl⟩ | ⟨k, rfl⟩) n
      · refine ⟨algebraMap B Q.P (δ.dpow n j), fun hn ↦ Q.algebraMap_mem_ext (δ.dpow_mem hn hj), keyC n _ _ ?_⟩
        rw [factorial_mul_dpow_eq_pow _ (Ideal.mem_map_of_mem f (Q.algebraMap_mem_ext hj)), ← map_pow, ← map_pow,
          ← factorial_mul_dpow_eq_pow δ hj, map_mul, map_natCast, map_mul, map_natCast]
      · refine ⟨(Nat.uniformBell n (k + 1) : Q.P) * Q.e (n * (k + 1)), fun hn ↦ ?_, ?_⟩
        · obtain ⟨m, hm⟩ : ∃ m, n * (k + 1) = m + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
          rw [hm]
          exact Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Q.e_succ_mem_aug m))
        · have he : ∀ m, f (Q.e m) = κ.dpow m (f (Q.e 1)) := fun m ↦ keyC m _ _ (by
            rw [factorial_mul_dpow_eq_pow _ (Ideal.mem_map_of_mem f (Q.e_one_mem_ext J)), ← map_pow, Q.e_one_pow,
              map_mul, map_natCast])
          beta_reduce
          rw [map_mul, map_natCast, he, he (k + 1),
            κ.dpow_comp (by omega) (Ideal.mem_map_of_mem f (Q.e_one_mem_ext J))]
    · intro n
      rcases n with _ | n
      · exact ⟨1, by simp, by rw [map_one, map_zero, κ.dpow_zero (zero_mem _)]⟩
      · exact ⟨0, fun _ ↦ zero_mem _, by rw [map_zero, κ.dpow_eval_zero (by omega)]⟩
    · intro x y hx hy ihx ihy n
      replace hx : x ∈ Q.ext J := hs.ge hx
      replace hy : y ∈ Q.ext J := hs.ge hy
      choose u hu hu' using ihx
      choose v hv hv' using ihy
      refine ⟨∑ k ∈ Finset.HasAntidiagonal.antidiagonal n, u k.1 * v k.2, fun hn ↦ Ideal.sum_mem _ fun k hk ↦ ?_, ?_⟩
      · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hk
        by_cases h0 : k.1 = 0
        · exact Ideal.mul_mem_left _ _ (hv _ (by omega))
        · exact Ideal.mul_mem_right _ _ (hu _ h0)
      · rw [map_add, κ.dpow_add (Ideal.mem_map_of_mem f hx) (Ideal.mem_map_of_mem f hy), map_sum]
        simp only [map_mul, hu', hv']
    · intro a x hx ih n
      replace hx : x ∈ Q.ext J := hs.ge hx
      obtain ⟨y, hy, hy'⟩ := ih n
      refine ⟨a ^ n * y, fun hn ↦ Ideal.mul_mem_left _ _ (hy hn), ?_⟩
      rw [smul_eq_mul, map_mul, map_mul, κ.dpow_mul (Ideal.mem_map_of_mem f hx), hy', map_pow]
  refine ⟨DividedPowers.ofInjective _ _ f hf κ rfl hmem, ⟨le_sup_left, fun {n} a ha ↦ key n _ _ ?_⟩,
    fun n ↦ key n _ _ ?_⟩
  · rw [factorial_mul_dpow_eq_pow _ (Q.algebraMap_mem_ext ha), ← map_pow,
      ← factorial_mul_dpow_eq_pow δ ha, map_mul, map_natCast]
  · rw [factorial_mul_dpow_eq_pow _ (Q.e_one_mem_ext J), Q.e_one_pow]
end GlobalTheory.PDA.Model
