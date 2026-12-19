-- Prove2me | solution 1 for ChoresWMMS.claim_13_lp_last
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:56:24.654767+00:00
-- url     : https://prove2.me/submissions/5b990263-f71c-44ab-a4a0-6ddebba1f30e

import Theorems.hex_29.hex_f2.Thm_ChoresWMMS_claim_13_share_split
import Theorems.hex_8b.hex_31.Thm_ChoresWMMS_group_average_ratio
import Theorems.hex_37.hex_6f.Thm_ChoresWMMS_thm4_instance_counts

open ChoresWMMS Finset

theorem solution (k : ℕ) (hk : 2 ≤ k) (X : FractionalAllocation (T4Agent k) (T4Item k))
    (hzM : ∀ a e, T4.isM2 k e = true → T4.agentGroup a ≠ k - 1 → T4.agentGroup a ≠ k →
      X.f a e = 0) :
    ∃ a, T4.agentGroup a = k ∧
      1 - betaShare k X (k - 1) ≤ fracCost (thm4Instance k) X a / T4.weight k k := by
  set G := univ.filter (fun a : T4Agent k => T4.agentGroup a = k) with hG
  set SM := univ.filter (fun e : T4Item k => T4.isM2 k e = true) with hSM
  have hwpos : ∀ j, 0 < T4.weight k j := by
    intro j; unfold T4.weight; split_ifs <;> positivity
  have hcnn : ∀ j e, 0 ≤ T4.cost k j e := by
    intro j e
    rcases e with u | ⟨g, q | q⟩
    · simp only [T4.cost]; split_ifs
      · norm_num
      · linarith [hwpos j]
    · simp only [T4.cost]; split_ifs <;> linarith [hwpos j, hwpos (g.val + 2)]
    · simp only [T4.cost]; split_ifs <;> linarith [hwpos j, hwpos (g.val + 2)]
  have hV : (thm4Instance k).Valid := ⟨fun a => hwpos _, fun a e => hcnn _ _⟩
  have hcM : ∀ e ∈ SM, T4.cost k k e = T4.weight k k := by
    intro e he
    have he' := (mem_filter.mp he).2
    rcases e with u | ⟨g, q | q⟩
    · simp [T4.isM2] at he'
    · simp [T4.isM2] at he'
    · simp only [T4.isM2, decide_eq_true_eq] at he'
      simp only [T4.cost]; rw [if_neg (by omega), if_pos he']
  have hcnt := (thm4_instance_counts k (by omega)).1 k (by omega) le_rfl
  have hWk : (((2 ^ k) ^ (k - 1) : ℕ) : ℝ) * T4.weight k k = 2 ^ (k - 2) :=
    (thm4_instance_counts k (by omega)).2.2.2 k hk le_rfl
  have hWsum : ∑ b ∈ G, (thm4Instance k).w b = 2 ^ (k - 2) := by
    have : ∀ b ∈ G, (thm4Instance k).w b = T4.weight k k := by
      intro b hb; simp [thm4Instance, (mem_filter.mp hb).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hG, hcnt, hWk]
  have hGne : G.Nonempty := by
    rw [← Finset.card_pos, hG, hcnt]; positivity
  -- group cost bound
  have hshare := claim_13_share_split k X k hk le_rfl hzM
  have hgroup : (1 - betaShare k X (k - 1)) * 2 ^ (k - 2) ≤
      ∑ b ∈ G, fracCost (thm4Instance k) X b := by
    have hle : ∀ b ∈ G, ∑ e ∈ SM, T4.weight k k * X.f b e ≤ fracCost (thm4Instance k) X b := by
      intro b hb
      have hbk : T4.agentGroup b = k := (mem_filter.mp hb).2
      unfold fracCost
      simp only [thm4Instance, hbk]
      calc ∑ e ∈ SM, T4.weight k k * X.f b e = ∑ e ∈ SM, T4.cost k k e * X.f b e :=
            Finset.sum_congr rfl (fun e he => by rw [hcM e he])
        _ ≤ ∑ e, T4.cost k k e * X.f b e :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun e _ _ => mul_nonneg (hcnn k e) (X.nonneg b e))
    have hsum := Finset.sum_le_sum hle
    have : ∑ b ∈ G, ∑ e ∈ SM, T4.weight k k * X.f b e =
        (1 - betaShare k X (k - 1)) * 2 ^ (k - 2) := by
      simp_rw [← Finset.mul_sum]
      rw [hshare, ← hWk]; push_cast; ring
    linarith
  obtain ⟨a, ha, hav⟩ := (group_average_ratio (thm4Instance k) hV X.f G hGne).1
  have hak : T4.agentGroup a = k := (mem_filter.mp ha).2
  refine ⟨a, hak, ?_⟩
  have hwa : (thm4Instance k).w a = T4.weight k k := by simp [thm4Instance, hak]
  rw [hWsum, hwa] at hav
  have hpow : (0 : ℝ) < 2 ^ (k - 2) := by positivity
  calc 1 - betaShare k X (k - 1) = (1 - betaShare k X (k - 1)) * 2 ^ (k - 2) / 2 ^ (k - 2) := by
        field_simp
    _ ≤ (∑ b ∈ G, fracCost (thm4Instance k) X b) / 2 ^ (k - 2) :=
        div_le_div_of_nonneg_right hgroup hpow.le
    _ ≤ fracCost (thm4Instance k) X a / T4.weight k k := by unfold fracCost; exact hav
