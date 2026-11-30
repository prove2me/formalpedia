-- Prove2me | solution 1 for PrescAnalytics.KNN.blk_asymptotics
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:39:39.016939+00:00
-- url     : https://prove2.me/submissions/9c4929ab-820b-44cf-9aa4-48a93fff09f1

import Mathlib
import Definitions.hex_3c.hex_aa.Def_PrescAnalytics_KNN_WalkBlocks

open MeasureTheory ProbabilityTheory Filter Topology

namespace PrescAnalytics.KNN.Aux_blk_asymptotics
open PrescAnalytics.KNN

theorem blk_ge_one {α : ℝ} (hα : 1 < α) (j : ℕ) : 1 ≤ blk α j := by
  unfold blk; exact Nat.le_floor (by push_cast; exact one_le_pow₀ hα.le)

theorem blk_mono {α : ℝ} (hα : 1 < α) : Monotone (blk α) := by
  intro a b hab; unfold blk
  exact Nat.floor_le_floor (pow_le_pow_right₀ hα.le hab)

theorem blk_tendsto {α : ℝ} (hα : 1 < α) : Tendsto (blk α) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hα)

theorem blk_succ_le {α : ℝ} (hα : 1 < α) (j : ℕ) : (blk α (j + 1) : ℝ) ≤ 2 * α * blk α j := by
  unfold blk
  have h1 : (⌊α ^ (j+1)⌋₊ : ℝ) ≤ α ^ (j+1) := Nat.floor_le (by positivity)
  have h2 : α ^ j < ⌊α ^ j⌋₊ + 1 := Nat.lt_floor_add_one _
  have h3 : (1 : ℝ) ≤ ⌊α ^ j⌋₊ := by exact_mod_cast blk_ge_one hα j
  have h4 : α ^ (j+1) = α * α ^ j := pow_succ' _ _
  have h5 : α * α ^ j ≤ α * (2 * ⌊α ^ j⌋₊) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

theorem kSeq_mono {C δ : ℝ} (hC : 0 < C) (hδ0 : 0 < δ) : Monotone (kSeq C δ) := by
  intro a b hab; unfold kSeq
  apply min_le_min
  · apply Nat.ceil_mono
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hab) hδ0.le
  · omega

theorem kSeq_le {C δ : ℝ} (hC : 0 < C) (N : ℕ) : (kSeq C δ N : ℝ) < C * (N : ℝ) ^ δ + 1 := by
  have : (kSeq C δ N : ℝ) ≤ ⌈C * (N : ℝ) ^ δ⌉₊ := Nat.cast_le.mpr (min_le_left _ _)
  exact lt_of_le_of_lt this (Nat.ceil_lt_add_one (by positivity))

theorem kSeq_ge {C δ : ℝ} (hC : 0 < C) (hδ1 : δ < 1) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ δ ≤ kSeq C δ N := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 - δ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hev := (tendsto_order.1 ht).2 (1 / (2 * C)) (by positivity)
  filter_upwards [hev, eventually_ge_atTop 4] with N hN hN4
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpow : (N : ℝ) ^ δ = (N : ℝ) ^ (-(1 - δ)) * N := by
    rw [← Real.rpow_add_one hNpos.ne']; congr 1; ring
  have hle : C * (N : ℝ) ^ δ ≤ N / 2 := by
    rw [hpow]
    have : C * (N : ℝ) ^ (-(1 - δ)) ≤ 1 / 2 := by
      have := mul_lt_mul_of_pos_left hN hC
      rw [show C * (1 / (2 * C)) = 1 / 2 by field_simp] at this; linarith
    nlinarith
  have hN4' : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hceil : ⌈C * (N : ℝ) ^ δ⌉₊ ≤ N - 1 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ C * (N : ℝ) ^ δ by positivity)
    have h2 : (⌈C * (N : ℝ) ^ δ⌉₊ : ℝ) < N - 1 := by linarith
    have h3 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [← h3] at h2; exact_mod_cast h2.le
  unfold kSeq
  rw [min_eq_left hceil]
  exact Nat.le_ceil _


theorem blk_div_pow {α : ℝ} (hα : 1 < α) :
    Tendsto (fun j => (blk α j : ℝ) / α ^ j) atTop (𝓝 1) := by
  have hp : Tendsto (fun j : ℕ => α ^ j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hα
  have hinv : Tendsto (fun j : ℕ => 1 - (α ^ j)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hinv tendsto_const_nhds (fun j => ?_) (fun j => ?_)
  · have hpos : 0 < α ^ j := by positivity
    have h2 : α ^ j < ⌊α ^ j⌋₊ + 1 := Nat.lt_floor_add_one _
    unfold blk
    rw [le_div_iff₀ hpos, sub_mul, inv_mul_cancel₀ hpos.ne']
    linarith
  · have hpos : 0 < α ^ j := by positivity
    unfold blk
    rw [div_le_one hpos]; exact Nat.floor_le hpos.le

theorem blk_ratio {α : ℝ} (hα : 1 < α) :
    Tendsto (fun j => (blk α (j + 1) : ℝ) / blk α j) atTop (𝓝 α) := by
  have h1 := blk_div_pow hα
  have h2 := h1.comp (tendsto_add_atTop_nat 1)
  have h3 : Tendsto (fun j => ((blk α (j+1) : ℝ) / α ^ (j+1)) / ((blk α j : ℝ) / α ^ j) * α)
      atTop (𝓝 (1 / 1 * α)) := (h2.div h1 one_ne_zero).mul tendsto_const_nhds
  rw [one_div_one, one_mul] at h3
  refine h3.congr fun j => ?_
  have hb : (0 : ℝ) < blk α j := by exact_mod_cast blk_ge_one hα j
  have hp : (0 : ℝ) < α ^ j := by positivity
  rw [pow_succ]
  field_simp

theorem natpow_tendsto {C δ : ℝ} (hC : 0 < C) (hδ0 : 0 < δ) :
    Tendsto (fun N : ℕ => C * (N : ℝ) ^ δ) atTop atTop :=
  ((tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop).const_mul_atTop hC

theorem kSeq_div {C δ : ℝ} (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun N : ℕ => (kSeq C δ N : ℝ) / (C * (N : ℝ) ^ δ)) atTop (𝓝 1) := by
  have ht := natpow_tendsto hC hδ0
  have hu : Tendsto (fun N : ℕ => 1 + (C * (N : ℝ) ^ δ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [kSeq_ge hC hδ1, ht.eventually_gt_atTop 0] with N hN hpos
    rw [le_div_iff₀ hpos]; linarith
  · filter_upwards [ht.eventually_gt_atTop 0] with N hpos
    have := kSeq_le hC (δ := δ) N
    rw [div_le_iff₀ hpos, add_mul, inv_mul_cancel₀ hpos.ne']; linarith

theorem kSeq_div_N {C δ : ℝ} (hC : 0 < C) (hδ1 : δ < 1) :
    Tendsto (fun N : ℕ => (kSeq C δ N : ℝ) / N) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(1 - δ)) + 1 / (N : ℝ)) atTop (𝓝 (C * 0 + 0)) :=
    (((tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).const_mul C).add
      tendsto_one_div_atTop_nhds_zero_nat
  rw [mul_zero, add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun N => by positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hpow : (N : ℝ) ^ δ = (N : ℝ) ^ (-(1 - δ)) * N := by
      rw [← Real.rpow_add_one hNpos.ne']; congr 1; ring
    have := kSeq_le hC (δ := δ) N
    rw [div_le_iff₀ hNpos, add_mul, one_div, inv_mul_cancel₀ hNpos.ne', mul_assoc, ← hpow]
    linarith

theorem kSeq_tendsto {C δ : ℝ} (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun N : ℕ => (kSeq C δ N : ℝ)) atTop atTop :=
  tendsto_atTop_mono' atTop (kSeq_ge hC hδ1) (natpow_tendsto hC hδ0)

theorem kSeq_blk_ratio {C δ α : ℝ} (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 1 < α) :
    Tendsto (fun j => (kSeq C δ (blk α (j + 1)) : ℝ) / kSeq C δ (blk α j)) atTop (𝓝 (α ^ δ)) := by
  have hk := kSeq_div hC hδ0 hδ1
  have hb := blk_tendsto hα
  have h1 := hk.comp (hb.comp (tendsto_add_atTop_nat 1))
  have h2 := hk.comp hb
  have hr : Tendsto (fun j => ((blk α (j + 1) : ℝ) / blk α j) ^ δ) atTop (𝓝 (α ^ δ)) :=
    (Real.continuousAt_rpow_const α δ (Or.inl (by linarith))).tendsto.comp (blk_ratio hα)
  have h3 := (h1.mul hr).div h2 one_ne_zero
  rw [one_mul, div_one] at h3
  refine h3.congr fun j => ?_
  simp only [Function.comp, Pi.div_apply]
  have hb0 : (0 : ℝ) < blk α j := by exact_mod_cast blk_ge_one hα j
  have hb1 : (0 : ℝ) < blk α (j+1) := by exact_mod_cast blk_ge_one hα (j+1)
  have hp0 : 0 < C * (blk α j : ℝ) ^ δ := by positivity
  have hp1 : 0 < C * (blk α (j+1) : ℝ) ^ δ := by positivity
  rw [Real.div_rpow hb1.le hb0.le]
  rcases eq_or_ne (kSeq C δ (blk α j) : ℝ) 0 with h | h
  · rw [h]; simp
  · field_simp


theorem inv1 (a : ℕ → ℝ) (β v : ℝ) (hβ : 1 < β) (hv : 0 < v) (j0 : ℕ)
    (hpos : ∀ j, j0 ≤ j → 0 ≤ a j)
    (hg : ∀ j, j0 ≤ j → β * a j ≤ a (j + 1)) (m : ℕ) :
    ∑ j ∈ Finset.Ico j0 (j0 + m), (if a j < v then a j else 0)
      ≤ (1 / (β - 1)) * min (a (j0 + m)) (β * v) := by
  have hb1 : 0 < β - 1 := by linarith
  have hc : 0 < 1 / (β - 1) := by positivity
  have hcb : 1 / (β - 1) * β = 1 / (β - 1) + 1 := by field_simp; ring
  induction m with
  | zero =>
    simp only [add_zero, Finset.Ico_self, Finset.sum_empty]
    exact mul_nonneg hc.le (le_min (hpos _ le_rfl) (by positivity))
  | succ m ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega : j0 ≤ j0 + m)]
    have ha := hpos (j0 + m) (by omega)
    have hg' := hg (j0 + m) (by omega)
    split_ifs with h
    · have hmin : β * a (j0 + m) ≤ min (a (j0 + m + 1)) (β * v) :=
        le_min hg' (by nlinarith)
      have h1 : min (a (j0 + m)) (β * v) ≤ a (j0 + m) := min_le_left _ _
      have h2 := mul_le_mul_of_nonneg_left h1 hc.le
      have h3 := mul_le_mul_of_nonneg_left hmin hc.le
      have h4 : 1 / (β - 1) * (β * a (j0 + m)) = 1 / (β - 1) * a (j0 + m) + a (j0 + m) := by
        rw [← mul_assoc, hcb]; ring
      linarith
    · have hmin : min (a (j0 + m)) (β * v) ≤ min (a (j0 + m + 1)) (β * v) :=
        min_le_min_right _ (by nlinarith)
      have := mul_le_mul_of_nonneg_left hmin hc.le
      linarith

theorem inv2 (a : ℕ → ℝ) (β v : ℝ) (hβ : 1 < β) (hv : 0 < v) (j0 : ℕ)
    (hpos : ∀ j, j0 ≤ j → 0 < a j)
    (hg : ∀ j, j0 ≤ j → β * a j ≤ a (j + 1)) (m : ℕ) :
    ∑ j ∈ Finset.Ico j0 (j0 + m), (if v ≤ a j then 1 / a j else 0)
      ≤ (β / (β - 1)) / v - (β / (β - 1)) / max (a (j0 + m)) v := by
  have hb1 : 0 < β - 1 := by linarith
  have hK : 0 < β / (β - 1) := by positivity
  induction m with
  | zero =>
    simp only [add_zero, Finset.Ico_self, Finset.sum_empty, sub_nonneg]
    exact div_le_div_of_nonneg_left hK.le hv (le_max_right _ _)
  | succ m ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega : j0 ≤ j0 + m)]
    have ha := hpos (j0 + m) (by omega)
    have hg' := hg (j0 + m) (by omega)
    split_ifs with h
    · have hmax : max (a (j0 + m)) v = a (j0 + m) := max_eq_left h
      have hmax' : max (a (j0 + m + 1)) v = a (j0 + m + 1) := max_eq_left (by nlinarith)
      rw [hmax] at ih; rw [hmax']
      have ha1 : 0 < a (j0 + m + 1) := by nlinarith
      -- K / a' ≤ (K - 1)/a
      have key : β / (β - 1) / a (j0 + m + 1) ≤ (β / (β - 1) - 1) / a (j0 + m) := by
        rw [div_le_div_iff₀ ha1 ha]
        have : β / (β - 1) - 1 = 1 / (β - 1) := by field_simp; ring
        rw [this]
        have e : β / (β - 1) * a (j0 + m) = 1 / (β - 1) * (β * a (j0 + m)) := by ring
        rw [e]; exact mul_le_mul_of_nonneg_left hg' (by positivity)
      have : (β / (β - 1) - 1) / a (j0 + m) = β / (β - 1) / a (j0 + m) - 1 / a (j0 + m) := by ring
      linarith
    · have hmax : max (a (j0 + m)) v = v := max_eq_right (by push Not at h; linarith)
      rw [hmax] at ih
      have : β / (β - 1) / max (a (j0 + m + 1)) v ≤ β / (β - 1) / v :=
        div_le_div_of_nonneg_left hK.le hv (le_max_right _ _)
      linarith


theorem sum_split (t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) (j0 n : ℕ) :
    ∑ j ∈ Finset.range n, t j ≤
      ∑ j ∈ Finset.range j0, t j + ∑ j ∈ Finset.Ico j0 (j0 + (max n j0 - j0)), t j := by
  rw [show j0 + (max n j0 - j0) = max n j0 by omega, Finset.sum_range_add_sum_Ico _ (le_max_right _ _)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (le_max_left _ _))
    (fun j _ _ => ht j)

theorem tsum_bounds (a : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j) (β : ℝ) (hβ : 1 < β) (j0 : ℕ)
    (hpos : ∀ j, j0 ≤ j → 0 < a j) (hg : ∀ j, j0 ≤ j → β * a j ≤ a (j + 1)) (v : ℝ) (hv : 0 < v) :
    (∑' j, ENNReal.ofReal (if a j < v then a j else 0))
        ≤ ENNReal.ofReal (((j0 : ℝ) + β / (β - 1)) * v) ∧
    (∑' j, ENNReal.ofReal (if v ≤ a j then 1 / a j else 0))
        ≤ ENNReal.ofReal (((j0 : ℝ) + β / (β - 1)) / v) := by
  have hb1 : 0 < β - 1 := by linarith
  constructor
  · refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    have ht : ∀ j, 0 ≤ (if a j < v then a j else 0) := fun j => by split_ifs <;> simp [ha0 j]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => ht j)]
    apply ENNReal.ofReal_le_ofReal
    refine (sum_split _ ht j0 n).trans ?_
    have h1 : ∑ j ∈ Finset.range j0, (if a j < v then a j else 0) ≤ j0 * v := by
      have := Finset.sum_le_card_nsmul (Finset.range j0) (fun j => if a j < v then a j else 0) v
        (fun j _ => by split_ifs with h <;> linarith)
      simpa using this
    have h2 := inv1 a β v hβ hv j0 (fun j hj => (hpos j hj).le) hg (max n j0 - j0)
    have h3 : 1 / (β - 1) * min (a (j0 + (max n j0 - j0))) (β * v) ≤ β / (β - 1) * v := by
      have := mul_le_mul_of_nonneg_left (min_le_right (a (j0 + (max n j0 - j0))) (β * v))
        (show 0 ≤ 1 / (β - 1) by positivity)
      calc _ ≤ 1 / (β - 1) * (β * v) := this
        _ = β / (β - 1) * v := by ring
    nlinarith
  · refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    have ht : ∀ j, 0 ≤ (if v ≤ a j then 1 / a j else 0) := fun j => by
      split_ifs <;> simp [ha0 j]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => ht j)]
    apply ENNReal.ofReal_le_ofReal
    refine (sum_split _ ht j0 n).trans ?_
    have h1 : ∑ j ∈ Finset.range j0, (if v ≤ a j then 1 / a j else 0) ≤ j0 * (1 / v) := by
      have := Finset.sum_le_card_nsmul (Finset.range j0) (fun j => if v ≤ a j then 1 / a j else 0)
        (1 / v) (fun j _ => by
          split_ifs with h
          · exact one_div_le_one_div_of_le hv h
          · positivity)
      simpa using this
    have h2 := inv2 a β v hβ hv j0 hpos hg (max n j0 - j0)
    have h3 : 0 ≤ β / (β - 1) / max (a (j0 + (max n j0 - j0))) v := by
      have : 0 < max (a (j0 + (max n j0 - j0))) v := lt_max_of_lt_right hv
      positivity
    have e : ((j0 : ℝ) + β / (β - 1)) / v = j0 * (1 / v) + β / (β - 1) / v := by ring
    rw [e]; linarith

end PrescAnalytics.KNN.Aux_blk_asymptotics
open PrescAnalytics.KNN PrescAnalytics.KNN.Aux_blk_asymptotics

theorem solution (C δ α ε : ℝ) (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 1 < α)
    (hε : 0 < ε) :
    (∀ j, 1 ≤ blk α j) ∧ Monotone (blk α) ∧ Tendsto (blk α) atTop atTop ∧
    (∀ j, (blk α (j + 1) : ℝ) ≤ 2 * α * blk α j) ∧ Monotone (kSeq C δ) ∧
    (∀ᶠ j in atTop, (blk α (j + 1) : ℝ) ≤ α * (1 + ε) * blk α j ∧
      (blkK C δ α j : ℝ) ≤ α * kSeq C δ (blk α j) ∧ 1 ≤ ε * blkK C δ α j ∧
      1 ≤ kSeq C δ (blk α j)) ∧
    Tendsto (blkMass C δ α ε) atTop (𝓝 0) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ v : ℝ, 0 < v →
      (∑' j, ENNReal.ofReal (if (blkK C δ α j : ℝ) < v then (blkK C δ α j : ℝ) else 0))
          ≤ ENNReal.ofReal (c * v) ∧
      (∑' j, ENNReal.ofReal (if v ≤ (blkK C δ α j : ℝ) then 1 / (blkK C δ α j : ℝ) else 0))
          ≤ ENNReal.ofReal (c / v)) := by
  have hαδ : 1 < α ^ δ := Real.one_lt_rpow hα hδ0
  have hαδ' : α ^ δ < α := by
    have := Real.rpow_lt_rpow_of_exponent_lt hα hδ1
    rwa [Real.rpow_one] at this
  have hkb : Tendsto (fun j => (kSeq C δ (blk α j) : ℝ)) atTop atTop :=
    (kSeq_tendsto hC hδ0 hδ1).comp (blk_tendsto hα)
  have hK : Tendsto (fun j => (blkK C δ α j : ℝ)) atTop atTop :=
    hkb.comp (tendsto_add_atTop_nat 1)
  have hrat := kSeq_blk_ratio hC hδ0 hδ1 hα
  refine ⟨blk_ge_one hα, blk_mono hα, blk_tendsto hα, blk_succ_le hα, kSeq_mono hC hδ0, ?_, ?_, ?_⟩
  · have hb := (tendsto_order.1 (blk_ratio hα)).2 (α * (1 + ε)) (by nlinarith)
    have hr := (tendsto_order.1 hrat).2 α hαδ'
    filter_upwards [hb, hr, hkb.eventually_ge_atTop 1, hK.eventually_ge_atTop (1 / ε)]
      with j h1 h2 h3 h4
    have hb0 : (0 : ℝ) < blk α j := by exact_mod_cast blk_ge_one hα j
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_lt_iff₀ hb0] at h1; exact h1.le
    · have h3' : (0 : ℝ) < kSeq C δ (blk α j) := by linarith
      rw [div_lt_iff₀ h3'] at h2; exact h2.le
    · rw [div_le_iff₀ hε] at h4; linarith
    · exact_mod_cast h3
  · have h1 := (kSeq_div_N hC hδ1).comp ((blk_tendsto hα).comp (tendsto_add_atTop_nat 1))
    have h2 := (tendsto_const_nhds (x := 1 + ε)).mul (h1.mul (blk_ratio hα))
    rw [zero_mul, mul_zero] at h2
    refine h2.congr fun j => ?_
    simp only [Function.comp, blkMass, blkK]
    have hb0 : (0 : ℝ) < blk α j := by exact_mod_cast blk_ge_one hα j
    have hb1 : (0 : ℝ) < blk α (j+1) := by exact_mod_cast blk_ge_one hα (j+1)
    field_simp
  · set β := (1 + α ^ δ) / 2 with hβdef
    have hβ1 : 1 < β := by rw [hβdef]; linarith
    have hr := (tendsto_order.1 (hrat.comp (tendsto_add_atTop_nat 1))).1 β (by rw [hβdef]; linarith)
    obtain ⟨j0, hj0⟩ := eventually_atTop.1 (hr.and (hK.eventually_ge_atTop 1))
    have hpos : ∀ j, j0 ≤ j → (0 : ℝ) < blkK C δ α j := fun j hj => by linarith [(hj0 j hj).2]
    have hg : ∀ j, j0 ≤ j → β * (blkK C δ α j : ℝ) ≤ blkK C δ α (j + 1) := by
      intro j hj
      have h := (hj0 j hj).1
      simp only [Function.comp] at h
      have hp := hpos j hj
      unfold blkK at hp ⊢
      rw [lt_div_iff₀ hp] at h; exact h.le
    have hb1 : 0 < β - 1 := by linarith
    refine ⟨(j0 : ℝ) + β / (β - 1), by positivity, fun v hv => ?_⟩
    exact tsum_bounds (fun j => (blkK C δ α j : ℝ)) (fun j => Nat.cast_nonneg _) β hβ1 j0 hpos hg v hv
