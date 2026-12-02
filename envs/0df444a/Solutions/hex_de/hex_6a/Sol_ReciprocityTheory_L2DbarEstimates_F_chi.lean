-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.F.chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:38:30.491513+00:00
-- url     : https://prove2.me/submissions/4d9db138-7434-4d69-8e74-11b7cc51b336

import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_a1.hex_c6.Def_ReciprocityTheory_L2DbarEstimates_Localization_PrimZeroOfNonpos
import Theorems.hex_21.hex_9c.Thm_ReciprocityTheory_L2DbarEstimates_F_EulerCharacteristicLength_sig_zero
import Theorems.hex_f6.hex_50.Thm_ReciprocityTheory_L2DbarEstimates_F_EulerCharacteristicLength_P_nonneg
import Theorems.hex_92.hex_a6.Thm_ReciprocityTheory_L2DbarEstimates_F_EulerCharacteristicLength_sig_nonneg
import Theorems.hex_ab.hex_b6.Thm_ReciprocityTheory_L2DbarEstimates_F_EulerCharacteristicLength_twoPow_pos
import Theorems.hex_30.hex_94.Thm_ReciprocityTheory_L2DbarEstimates_F_EulerCharacteristicLength_sig_pos
import Theorems.hex_e7.hex_2b.Thm_ReciprocityTheory_L2DbarEstimates_F_EulerCharacteristicLength_P_mono
import Theorems.hex_c3.hex_62.Thm_ReciprocityTheory_L2DbarEstimates_F_EulerCharacteristicLength_sig_mono
import Theorems.hex_1c.hex_cf.Thm_ReciprocityTheory_L2DbarEstimates_F_EulerCharacteristicLength_chiF_eq
import Theorems.hex_51.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_F_EulerCharacteristicLength_deriv_chiF
import Theorems.hex_e6.hex_40.Thm_ReciprocityTheory_L2DbarEstimates_F_EulerCharacteristicLength_deriv2_chiF
import Theorems.hex_53.hex_31.Thm_ReciprocityTheory_L2DbarEstimates_F_EulerCharacteristicLength_exists_m
import Theorems.hex_29.hex_f1.Thm_ReciprocityTheory_L2DbarEstimates_F_EulerCharacteristicLength_chiF_contDiff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section
open EulerCharacteristicLength
namespace ReciprocityTheory.L2DbarEstimates.F
theorem _root_.solution : ChiStatement := by
  intro a R hR
  choose B hB using hR
  have hμpos : 0 < min (sig 1) (P 1) := lt_min (sig_pos one_pos) (twoPow_pos one_pos)
  set μ := min (sig 1) (P 1) with hμ
  set c : ℕ → ℝ := fun k => max 0 (B (a + k + 2)) / μ with hcdef
  have hc0 : ∀ k, 0 ≤ c k := fun k => div_nonneg (le_max_left _ _) hμpos.le
  refine ⟨chiF c a, chiF_contDiff c a, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have h0 : ∀ k : ℕ, c k * sig (t - (a + k)) = 0 := fun k => by
      have := k.cast_nonneg (α := ℝ)
      rw [sig_zero (by linarith), mul_zero]
    simp only [chiF, h0, tsum_zero]
  · intro t
    obtain ⟨m, hm⟩ := exists_m a t
    rw [chiF_eq hm]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hc0 k) (sig_nonneg _)
  · intro t
    obtain ⟨m, hm⟩ := exists_m a t
    rw [deriv_chiF hm]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hc0 k) (P_nonneg _)
  · intro t
    obtain ⟨m, hm⟩ := exists_m a t
    rw [deriv2_chiF hm]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hc0 k) (expNegInvGlue.nonneg _)
  · intro t ht
    set k := ⌊t - a - 1⌋₊ with hk
    have hk1 : (k:ℝ) ≤ t - a - 1 := Nat.floor_le (by linarith)
    have hk2 : t - a - 1 < k + 1 := Nat.lt_floor_add_one _
    have hm : t < a + ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hkm : k ∈ Finset.range (k + 2) := Finset.mem_range.2 (by omega)
    have hRB : R t ≤ B (a + k + 2) := hB (a + k + 2) ⟨t, by simp only [mem_Iic]; linarith, rfl⟩
    have hcμ : c k * μ = max 0 (B (a + k + 2)) := by
      simp only [hcdef]; field_simp
    have hs1 : 1 ≤ t - (a + k) := by linarith
    have hbase : R t ≤ c k * μ := by rw [hcμ]; exact hRB.trans (le_max_right _ _)
    constructor
    · rw [chiF_eq hm]
      refine hbase.trans ((mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (sig_mono hs1))
        (hc0 k)).trans ?_)
      exact Finset.single_le_sum (f := fun k => c k * sig (t - (a + k)))
        (fun i _ => mul_nonneg (hc0 i) (sig_nonneg _)) hkm
    · rw [deriv_chiF hm]
      refine hbase.trans ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (P_mono hs1))
        (hc0 k)).trans ?_)
      exact Finset.single_le_sum (f := fun k => c k * P (t - (a + k)))
        (fun i _ => mul_nonneg (hc0 i) (P_nonneg _)) hkm
end ReciprocityTheory.L2DbarEstimates.F
