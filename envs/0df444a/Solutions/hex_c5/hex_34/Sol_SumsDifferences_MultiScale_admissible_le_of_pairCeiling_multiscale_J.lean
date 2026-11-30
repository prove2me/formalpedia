-- Prove2me | solution 1 for SumsDifferences.MultiScale.admissible_le_of_pairCeiling_multiscale_J
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:41:58.346858+00:00
-- url     : https://prove2.me/submissions/02443cb5-56e9-4af7-92b8-59b46b9fa256

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Theorems.hex_bc.hex_26.Thm_SumsDifferences_MultiScale_card_sub_pow_le_multiscale
public import Theorems.hex_10.hex_00.Thm_SumsDifferences_admissible_le_of_rpow_bound


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.MultiScale
namespace SumsDifferences.MultiScale
theorem _root_.solution {θ lam C : ℝ} (hlam : 1 ≤ lam) (hC : 0 < C)
    (hpair : ∀ X Y : Finset ℤ, (#(X - Y) : ℝ) ≤ C * (#(X + Y) : ℝ) ^ lam)
    (h : Admissible θ) {J : ℕ} (hJ : 1 ≤ J) : θ ≤ 2 - 1 / lam + 1 / J := by
  have hlam0 : 0 < lam := by linarith
  have ha : 0 ≤ 1 - 1 / lam := by rw [sub_nonneg, div_le_one hlam0]; exact hlam
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  set e : ℝ := 1 + J * (1 - 1 / lam) with he
  have he0 : 0 ≤ e := by positivity
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (2 : ℝ) ^ (2 * 4 ^ J) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  set c : ℝ := C ^ (1 / lam) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hC _
  refine admissible_le_of_rpow_bound (C := c * k ^ (e / J)) (by positivity) ?_ h
  intro A B hA hB hs
  have hmain := card_sub_pow_le_multiscale (K := 2) hA hB hs hlam hC (fun X _ => hpair X B) J
  rw [← hk] at hmain
  have hm0 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hms : (#A : ℝ) ≤ #(A + B) := by exact_mod_cast card_le_card_add_right hB
  have hs0 : (0 : ℝ) < #(A + B) := hm0.trans_le hms
  set s : ℝ := (#(A + B) : ℝ)
  set d : ℝ := (#(A - B) : ℝ)
  have hd0 : 0 ≤ d := by positivity
  have hcs : 0 ≤ c * s := by positivity
  have hks : 0 ≤ k * s := by positivity
  have hkse : 0 ≤ (k * s) ^ e := Real.rpow_nonneg hks _
  have hJi : (0 : ℝ) ≤ 1 / (J : ℝ) := by positivity
  have h2 : (k * #A) ^ e ≤ (k * s) ^ e :=
    Real.rpow_le_rpow (by positivity) (by gcongr) he0
  have hdJ : d ^ J ≤ (c * s) ^ J * (k * s) ^ e := hmain.trans (by gcongr)
  -- take `J`-th roots
  have hJne : (J : ℝ) ≠ 0 := hJ0.ne'
  have hroot : d = (d ^ J) ^ (1 / (J : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0, mul_one_div_cancel hJne, Real.rpow_one]
  rw [hroot]
  calc (d ^ J) ^ (1 / (J : ℝ)) ≤ ((c * s) ^ J * (k * s) ^ e) ^ (1 / (J : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg hd0 _) hdJ hJi
    _ = c * s * (k * s) ^ (e / J) := by
        rw [Real.mul_rpow (pow_nonneg hcs _) hkse, ← Real.rpow_natCast,
          ← Real.rpow_mul hcs, mul_one_div_cancel hJne, Real.rpow_one,
          ← Real.rpow_mul hks, mul_one_div]
    _ = c * k ^ (e / J) * s ^ (2 - 1 / lam + 1 / J) := by
        rw [Real.mul_rpow hk0.le hs0.le]
        have : (2 : ℝ) - 1 / lam + 1 / J = 1 + e / J := by
          rw [he]; field_simp; ring
        rw [this, Real.rpow_add hs0, Real.rpow_one]; ring
end SumsDifferences.MultiScale
