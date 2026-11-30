-- Prove2me | solution 1 for GlobalTheory.LgSubst.coeff_subst_of_pow_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:21:19.5236+00:00
-- url     : https://prove2.me/submissions/bfae5c16-1f91-479b-9d70-631b0735b9f1

import Mathlib
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowEqZeroOfDegreeLt
import Theorems.hex_09.hex_d9.Thm_GlobalTheory_LgSubst_coeff_pow_eq_zero_of_degree_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh
open GlobalTheory GlobalTheory.LgSubst
namespace GlobalTheory.LgSubst
theorem _root_.solution {M : ℕ} {C : Type} [Field C] (p : ℕ) (hp : 2 ≤ p)
    (L : PowerSeries C) (hL : ∀ m, (∀ n, m ≠ p ^ n) → PowerSeries.coeff m L = 0)
    (s : MvPowerSeries (Fin M) C) (hs : constantCoeff s = 0) (α : Fin M →₀ ℕ) :
    coeff α (PowerSeries.subst s L) =
      ∑ n ∈ Finset.range (α.degree + 1), PowerSeries.coeff (p ^ n) L * coeff α (s ^ (p ^ n)) := by
  classical
  have hsub : PowerSeries.HasSubst s := PowerSeries.HasSubst.of_constantCoeff_zero hs
  have hinj : Function.Injective (fun n : ℕ => p ^ n) := Nat.pow_right_injective hp
  rw [PowerSeries.coeff_subst hsub]
  rw [finsum_eq_sum_of_support_subset (s := (Finset.range (α.degree + 1)).image (fun n => p ^ n))]
  · rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    simp only [smul_eq_mul]
  · intro m hm
    rw [Function.mem_support] at hm
    by_cases hpt : ∃ n, m = p ^ n
    · obtain ⟨n, rfl⟩ := hpt
      rw [Finset.coe_image, Set.mem_image]
      refine ⟨n, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hn
      apply hm
      have hlt : n < p ^ n := Nat.lt_pow_self (by omega)
      rw [coeff_pow_eq_zero_of_degree_lt s hs _ α (by omega), smul_zero]
    · push_neg at hpt
      exact absurd (by rw [hL m hpt, zero_smul]) hm
end GlobalTheory.LgSubst
