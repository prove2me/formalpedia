-- Prove2me | solution 1 for ChoresWMMS.claim_13_lp_constraint
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:53:44.415419+00:00
-- url     : https://prove2.me/submissions/0e7d8215-e745-4772-a49e-2b81565d722a

import Theorems.hex_88.hex_26.Thm_ChoresWMMS_claim_13_step
import Theorems.hex_5a.hex_fd.Thm_ChoresWMMS_claim_13_group_cost
import Theorems.hex_8b.hex_31.Thm_ChoresWMMS_group_average_ratio
import Theorems.hex_37.hex_6f.Thm_ChoresWMMS_thm4_instance_counts

open ChoresWMMS Finset

theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k)
    (X : FractionalAllocation (T4Agent k) (T4Item k)) (p : ℕ) (hp2 : 2 ≤ p) (hpk : p ≤ k - 1)
    (hzM : ∀ a e, T4.isM2 p e = true → T4.agentGroup a ≠ p - 1 → T4.agentGroup a ≠ p →
      X.f a e = 0)
    (hzT : ∀ a e, (T4.inB (p + 1) e = true ∧ T4.itemGroup e = p + 1) → T4.agentGroup a ≠ p →
      X.f a e = 0) :
    ∃ a, T4.agentGroup a = p ∧
      2 - 4 / (2 : ℝ) ^ k + betaShare k X p - betaShare k X (p - 1) ≤
        fracCost (thm4Instance k) X a / T4.weight k p := by
  have he2 : ε ^ 2 < 1 := by nlinarith
  have h4 : (4 : ℝ) < 4 / ε ^ 2 := by rw [lt_div_iff₀ (by positivity)]; nlinarith
  have hk5 : 4 < k := by exact_mod_cast lt_trans h4 hk
  set G := univ.filter (fun a : T4Agent k => T4.agentGroup a = p) with hG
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
  have hV : (thm4Instance k).Valid :=
    ⟨fun a => hwpos _, fun a e => hcnn _ _⟩
  -- the group G_p is nonempty and has total weight 2^(p-2)
  have hcnt := (thm4_instance_counts k (by omega)).1 p (by omega) (by omega)
  have hWsum : ∑ b ∈ G, (thm4Instance k).w b = 2 ^ (p - 2) := by
    have : ∀ b ∈ G, (thm4Instance k).w b = T4.weight k p := by
      intro b hb; simp [thm4Instance, (mem_filter.mp hb).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hG, hcnt]
    exact ((thm4_instance_counts k (by omega)).2.2.2 p hp2 (by omega))
  have hGne : G.Nonempty := by
    rw [← Finset.card_pos, hG, hcnt]; positivity
  -- chain
  have hstep := (claim_13_step ε hε0 hε1 k hk p hp2 hpk (betaShare k X (p - 1))
    (betaShare k X p)).2.2.2
  have hcost := claim_13_group_cost k X p hp2 (by omega) hzM hzT
  obtain ⟨a, ha, hav⟩ := (group_average_ratio (thm4Instance k) hV X.f G hGne).1
  have hap : T4.agentGroup a = p := (mem_filter.mp ha).2
  refine ⟨a, hap, ?_⟩
  have hwa : (thm4Instance k).w a = T4.weight k p := by simp [thm4Instance, hap]
  rw [hWsum, hwa] at hav
  have hpow : (0 : ℝ) < 2 ^ (p - 2) := by positivity
  calc 2 - 4 / (2 : ℝ) ^ k + betaShare k X p - betaShare k X (p - 1)
      ≤ _ := hstep
    _ ≤ (∑ b ∈ G, fracCost (thm4Instance k) X b) / 2 ^ (p - 2) :=
        div_le_div_of_nonneg_right hcost hpow.le
    _ ≤ fracCost (thm4Instance k) X a / T4.weight k p := by
        unfold fracCost; exact hav
