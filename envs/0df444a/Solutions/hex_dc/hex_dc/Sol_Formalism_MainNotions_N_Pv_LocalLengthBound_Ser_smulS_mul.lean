-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.Ser.smulS_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:35:22.87066+00:00
-- url     : https://prove2.me/submissions/53873297-8373-4f25-8afb-0211cc391cea

import Mathlib
import Definitions.hex_81.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSAddLeft
import Theorems.hex_f5.hex_35.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_eq_sum
import Theorems.hex_41.hex_54.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_smulS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Classical
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]
private theorem exists_nat_gt_int_sub (k m : ℤ) : ∃ N : ℕ, k - m < N := by
  first
  | exact exists_nat_gt (k - m)
  | exact ⟨(k - m).toNat + 1, by omega⟩
  | exact ⟨(k - m).toNat + 1, by have := Int.self_le_toNat (k - m); omega⟩
end Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
end
end

set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
theorem _root_.solution {m : ℤ} {f : ℤ → V} (hf : LB m f) (g h : PowerSeries LL) :
    smulS (g * h) f = smulS g (smulS h f) := by
  funext k
  obtain ⟨N, hN⟩ := exists_nat_gt_int_sub k m
  have hR : ∀ i : ℕ, smulS h f (k - i) =
      ∑ j ∈ Finset.range N, PowerSeries.coeff j h • f (k - i - j) :=
    fun i => smulS_eq_sum hf h (k - i) N (by omega)
  have hzero : ∀ i j : ℕ, N ≤ i + j → f (k - i - j) = 0 := fun i j hij => hf _ (by omega)
  calc smulS (g * h) f k
      = ∑ n ∈ Finset.range N, PowerSeries.coeff n (g * h) • f (k - n) :=
        smulS_eq_sum hf _ k N hN
    _ = ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1),
          (PowerSeries.coeff i g * PowerSeries.coeff (n - i) h) • f (k - i - (n - i : ℕ)) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [PowerSeries.coeff_mul, Finset.sum_smul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hin : i ≤ n := by
          simp only [Finset.mem_range, Nat.succ_eq_add_one] at hi
          omega
        have e : k - (n : ℤ) = k - i - ((n - i : ℕ) : ℤ) := by omega
        rw [e]
        try rfl
    _ = ∑ i ∈ Finset.range N, ∑ n ∈ Finset.Ico i N,
          (PowerSeries.coeff i g * PowerSeries.coeff (n - i) h) • f (k - i - (n - i : ℕ)) :=
        Finset.sum_comm' fun n i => by
          simp only [Finset.mem_range, Finset.mem_Ico]
          constructor <;> intro hh <;> omega
    _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
          (PowerSeries.coeff i g * PowerSeries.coeff j h) • f (k - i - j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Nat.add_sub_cancel_left]
    _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          (PowerSeries.coeff i g * PowerSeries.coeff j h) • f (k - i - j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        apply Finset.sum_subset
        · intro j hj
          simp only [Finset.mem_range] at hj ⊢
          omega
        · intro j hj hj'
          simp only [Finset.mem_range, not_lt] at hj hj'
          simp only [hzero i j (by omega), smul_zero]
    _ = smulS g (smulS h f) k := by
        rw [smulS_eq_sum (LB_smulS hf h) g k N hN]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hR, Finset.smul_sum, smul_smul]
end Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
