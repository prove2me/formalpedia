-- Prove2me | solution 1 for OnlineWass.reward_gap
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T04:33:34.033668+00:00
-- url     : https://prove2.me/submissions/43fd32e3-8a9d-47f0-8f68-f1104e3f610f

import Mathlib
import Definitions.hex_33.hex_98.Def_OnlineWass_Model
import Definitions.hex_d8.hex_3f.Def_OnlineWass_igd

open MeasureTheory

namespace OnlineWassPortRewardGap

open OnlineWass

private lemma price_nonneg {k m T : ℕ} {Θ : Type*} (M : Model k m Θ)
    (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (γ : Fin T → Fin m → ℝ)
    (H : Fin T → Θ) (t : ℕ) : 0 ≤ price M sel γ H t := by
  induction t with
  | zero => simp [price]
  | succ t ih =>
    intro i; simp only [price]; split_ifs
    · exact le_max_right _ _
    · exact ih i

private lemma budget_nonneg {k m T : ℕ} {Θ : Type*}
    (M : Model k m Θ) (hA : Assumption1ab M) (c : Fin m → ℝ) (hc : 0 ≤ c)
    (γ : Fin T → Fin m → ℝ) (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (H : Fin T → Θ) (s : ℕ) :
    0 ≤ budget M sel γ c H s := by
  induction s with
  | zero => exact hc
  | succ s ih =>
    intro i; simp only [budget, Pi.zero_apply]; split_ifs with hs
    · dsimp only; unfold admit; split_ifs with hadm
      · linarith [hadm i]
      · rw [hA.g_zero]; have hih := ih i; simp only [Pi.zero_apply] at hih; linarith
    · exact ih i

private lemma budget_ge_c_sub_virtual {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (hsel : IsTieBreak M sel)
    (H : Fin T → Θ) (s : ℕ) (hs : s ≤ T) (i : Fin m) :
    c i - ∑ j : Fin T, (if (j : ℕ) < s then M.g (virtualAction M sel γ H j) (H j) i else 0) ≤
      budget M sel γ c H s i := by
  induction s with
  | zero => simp [budget]
  | succ s ih =>
    have hs_lt : s < T := hs
    have hih := ih (Nat.le_of_lt hs_lt)
    have hsplit :
        ∑ j : Fin T, (if (j : ℕ) < s + 1 then M.g (virtualAction M sel γ H j) (H j) i else 0) =
        (∑ j : Fin T, (if (j : ℕ) < s then M.g (virtualAction M sel γ H j) (H j) i else 0)) +
          M.g (virtualAction M sel γ H ⟨s, hs_lt⟩) (H ⟨s, hs_lt⟩) i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨s, hs_lt⟩ : Fin T)),
          ← Finset.add_sum_erase Finset.univ (fun j : Fin T => if (j : ℕ) < s then M.g (virtualAction M sel γ H j) (H j) i else 0)
            (Finset.mem_univ (⟨s, hs_lt⟩ : Fin T))]
      simp only [Nat.lt_succ_self, ↓reduceIte, lt_irrefl, zero_add]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : (j : ℕ) ≠ s := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hiff : (j : ℕ) < s + 1 ↔ (j : ℕ) < s := by omega
      simp [hiff]
    rw [hsplit]
    simp only [budget, hs_lt, ↓reduceDIte]
    have hle_g : M.g (admit M (budget M sel γ c H s) (virtualAction M sel γ H ⟨s, hs_lt⟩) (H ⟨s, hs_lt⟩))
        (H ⟨s, hs_lt⟩) i ≤ M.g (virtualAction M sel γ H ⟨s, hs_lt⟩) (H ⟨s, hs_lt⟩) i := by
      unfold admit; split_ifs
      · exact le_rfl
      · rw [hA.g_zero]
        exact hA.g_nonneg _ (hsel.mem _ (price_nonneg M sel γ H s) _) _ i
    linarith

end OnlineWassPortRewardGap

open OnlineWass

theorem solution {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (M : Model k m Θ) (q : ℝ) (hA : Assumption1 M q)
    (hf0 : ∀ θ, 0 ≤ M.f 0 θ) (c : Fin m → ℝ) (hc : 0 ≤ c) (γ : Fin T → Fin m → ℝ)
    (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (hsel : IsTieBreak M sel) (H : Fin T → Θ) :
    virtualReward M sel γ H - onlineReward M sel γ c H ≤
        q * ∑ i, ∑ t, M.g (virtualAction M sel γ H t) (H t) i *
          (if c i < ∑ j ∈ Finset.Iic t, M.g (virtualAction M sel γ H j) (H j) i then 1 else 0) ∧
      q * (∑ i, ∑ t, M.g (virtualAction M sel γ H t) (H t) i *
          (if c i < ∑ j ∈ Finset.Iic t, M.g (virtualAction M sel γ H j) (H j) i then 1 else 0)) ≤
        q * overshoot M sel γ c H := by
  have hxt_mem : ∀ t : Fin T, virtualAction M sel γ H t ∈ M.X := fun t =>
    hsel.mem _ (OnlineWassPortRewardGap.price_nonneg M sel γ H t) _
  constructor
  · unfold virtualReward onlineReward
    rw [← Finset.sum_sub_distrib, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    unfold action admit
    split_ifs with hadm
    · rw [sub_self]
      refine mul_nonneg hA.q_pos.le (Finset.sum_nonneg fun i _ => mul_nonneg (hA.g_nonneg _ (hxt_mem t) _ i) ?_)
      split_ifs <;> norm_num
    · push Not at hadm
      obtain ⟨i₀, hi₀⟩ := hadm
      have hb_nn : 0 ≤ budget M sel γ c H t i₀ :=
        OnlineWassPortRewardGap.budget_nonneg M hA.toAssumption1ab c hc γ sel H t i₀
      have hg_pos : 0 < M.g (virtualAction M sel γ H t) (H t) i₀ := lt_of_le_of_lt hb_nn hi₀
      have hb_ge := OnlineWassPortRewardGap.budget_ge_c_sub_virtual M hA.toAssumption1ab c γ sel hsel H t (Nat.le_of_lt t.2) i₀
      have hsum_Iic : ∑ j ∈ Finset.Iic t, M.g (virtualAction M sel γ H j) (H j) i₀ =
          (∑ j : Fin T, if (j : ℕ) < (t : ℕ) then M.g (virtualAction M sel γ H j) (H j) i₀ else 0) +
            M.g (virtualAction M sel γ H t) (H t) i₀ := by
        rw [← Finset.add_sum_erase (Finset.Iic t) _ (Finset.mem_Iic.mpr le_rfl), add_comm]
        congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp only [Finset.mem_erase, Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hne, hle⟩ => lt_of_le_of_ne hle (Fin.val_ne_of_ne hne),
          fun hlt => ⟨Fin.ne_of_lt hlt, le_of_lt hlt⟩⟩
      have hci_lt : c i₀ < ∑ j ∈ Finset.Iic t, M.g (virtualAction M sel γ H j) (H j) i₀ := by linarith
      have hfq : M.f (virtualAction M sel γ H t) (H t) ≤ q * M.g (virtualAction M sel γ H t) (H t) i₀ :=
        hA.f_le_q_mul_g _ (hxt_mem t) (H t) i₀ hg_pos
      have hsingle : M.g (virtualAction M sel γ H t) (H t) i₀ ≤
          ∑ i, M.g (virtualAction M sel γ H t) (H t) i *
            (if c i < ∑ j ∈ Finset.Iic t, M.g (virtualAction M sel γ H j) (H j) i then 1 else 0) := by
        have h1 := Finset.single_le_sum (f := fun i => M.g (virtualAction M sel γ H t) (H t) i *
            (if c i < ∑ j ∈ Finset.Iic t, M.g (virtualAction M sel γ H j) (H j) i then 1 else 0))
          (fun i _ => mul_nonneg (hA.g_nonneg _ (hxt_mem t) _ i) (by split_ifs <;> norm_num))
          (Finset.mem_univ i₀)
        simpa [hci_lt] using h1
      have hmul := mul_le_mul_of_nonneg_left hsingle hA.q_pos.le
      linarith [hf0 (H t)]
  · refine mul_le_mul_of_nonneg_left ?_ hA.q_pos.le
    unfold overshoot
    refine Finset.sum_le_sum fun i _ => ?_
    let S : Finset (Fin T) := Finset.univ.filter fun t =>
      c i < ∑ j ∈ Finset.Iic t, M.g (virtualAction M sel γ H j) (H j) i
    have hS_sum :
        ∑ t : Fin T, M.g (virtualAction M sel γ H t) (H t) i *
          (if c i < ∑ j ∈ Finset.Iic t, M.g (virtualAction M sel γ H j) (H j) i then 1 else 0) =
        ∑ t ∈ S, M.g (virtualAction M sel γ H t) (H t) i := by
      have hite : ∀ t : Fin T,
          M.g (virtualAction M sel γ H t) (H t) i *
            (if c i < ∑ j ∈ Finset.Iic t, M.g (virtualAction M sel γ H j) (H j) i then 1 else 0) =
          if c i < ∑ j ∈ Finset.Iic t, M.g (virtualAction M sel γ H j) (H j) i then
            M.g (virtualAction M sel γ H t) (H t) i else 0 := fun t => by split_ifs <;> ring
      simp_rw [hite, ← Finset.sum_filter]
      rfl
    rw [hS_sum]
    by_cases hSne : S.Nonempty
    · let t₀ : Fin T := S.min' hSne
      have ht₀_mem : t₀ ∈ S := Finset.min'_mem S hSne
      have ht₀_gt : c i < ∑ j ∈ Finset.Iic t₀, M.g (virtualAction M sel γ H j) (H j) i :=
        (Finset.mem_filter.mp ht₀_mem).2
      have hS_sub : S ⊆ Finset.univ.filter (fun t : Fin T => t₀ ≤ t) := fun t ht =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ t, Finset.min'_le S t ht⟩
      have hle_tail : ∑ t ∈ S, M.g (virtualAction M sel γ H t) (H t) i ≤
          ∑ t ∈ Finset.univ.filter (fun t : Fin T => t₀ ≤ t), M.g (virtualAction M sel γ H t) (H t) i :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun t _ _ => hA.g_nonneg _ (hxt_mem t) _ i
      have hpart : ∑ t : Fin T, M.g (virtualAction M sel γ H t) (H t) i =
          (∑ t ∈ Finset.univ.filter (fun t : Fin T => t < t₀), M.g (virtualAction M sel γ H t) (H t) i) +
          (∑ t ∈ Finset.univ.filter (fun t : Fin T => t₀ ≤ t), M.g (virtualAction M sel γ H t) (H t) i) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin T => t < t₀)]
        congr 2; ext t; simp [not_lt]
      have hIic_eq : ∑ j ∈ Finset.Iic t₀, M.g (virtualAction M sel γ H j) (H j) i =
          (∑ j ∈ Finset.univ.filter (fun t : Fin T => t < t₀), M.g (virtualAction M sel γ H j) (H j) i) +
            M.g (virtualAction M sel γ H t₀) (H t₀) i := by
        rw [← Finset.add_sum_erase (Finset.Iic t₀) _ (Finset.mem_Iic.mpr le_rfl), add_comm]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp only [Finset.mem_erase, Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hne, hle⟩ => lt_of_le_of_ne hle hne, fun hlt => ⟨ne_of_lt hlt, le_of_lt hlt⟩⟩
      have hgt₀_le1 : M.g (virtualAction M sel γ H t₀) (H t₀) i ≤ 1 :=
        hA.g_le_one _ (hxt_mem t₀) _ i
      refine le_max_of_le_left ?_
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
      exact le_max_right _ _
