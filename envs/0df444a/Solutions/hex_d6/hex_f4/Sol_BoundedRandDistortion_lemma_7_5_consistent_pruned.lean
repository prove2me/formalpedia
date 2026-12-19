-- Prove2me | solution 1 for BoundedRandDistortion.lemma_7_5_consistent_pruned
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:17:01.537483+00:00
-- url     : https://prove2.me/submissions/b1744a5f-6eb1-47a3-a073-d8d2bb86a20a

import Definitions.hex_29.hex_5a.Def_BoundedRandDistortion_IsRepApxPrunedLottery
import Definitions.hex_f1.hex_ad.Def_BoundedRandDistortion_LotteryDistortionAtMost
import Definitions.hex_89.hex_aa.Def_BoundedRandDistortion_lam
import Theorems.hex_d0.hex_bc.Thm_BoundedRandDistortion_lemma_6_3_regular_distortion
import Theorems.hex_8e.hex_4f.Thm_BoundedRandDistortion_claim_A_1_least_lambda

import Definitions.hex_cf.hex_94.Def_BoundedRandDistortion_IsStronglyConsistent
import Theorems.hex_5a.hex_47.Thm_BoundedRandDistortion_lemma_7_4_pruning_survivor

open BoundedRandDistortion

private theorem restriction_cost {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (θ : ℝ) (hθ0 : 1 / 2 < θ) (hθ1 : θ < 1)
    (k : ℕ) (hk : 7 ≤ k) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc : 1 / ((k : ℝ) + 1) + ε ≤ 2 / (k : ℝ))
    (D : C → ℝ) (hD : IsRepApxPrunedLottery E ε k θ D)
    (d : V ⊕ C → V ⊕ C → ℝ) (hd : IsPseudometric d) (hcd : IsConsistent E d)
    (b : ℝ) (hs : ∀ S : Finset C, IsQuasiKernel (majorityDigraph E θ) S →
      ∃ j ∈ S, socialCost d j ≤ b) :
    expectedCost d D ≤ (1 + 2 * lam θ k ε) * b := by
  classical
  obtain ⟨S, hS, q, hq, rfl⟩ := hD
  have hreg : IsRegular (E.restrict S) θ := by
    intro a b
    by_cases hab : a = b
    · subst b
      simpa [sPair] using hθ0
    have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
    have hlt : sPair E a.val b.val < θ := by
      by_contra! h
      exact hS.1 _ a.property _ b.property ⟨hne, h⟩
    rw [sPair, if_neg hne] at hlt
    rw [sPair, if_neg hab]
    exact hlt
  have hl := (claim_A_1_least_lambda θ ε k hθ0 hθ1 hε0 hε1 hk hc).1
  have hbound := (lemma_6_3_regular_distortion (E.restrict S) θ hreg hθ1.le k hk ε hε0 hε1 hc q hq).1 _ hl
  let e : V ⊕ S → V ⊕ C := Sum.map id Subtype.val
  let d' := fun a b => d (e a) (e b)
  have hd' : IsPseudometric d' :=
    ⟨fun a b => hd.1 _ _, fun a => hd.2.1 _, fun a b => hd.2.2.1 _ _,
      fun a b c => hd.2.2.2 _ _ _⟩
  have hcd' : IsConsistent (E.restrict S) d' := fun v a b h => hcd v a.val b.val h
  have hcost : expectedCost d (pushLottery S q) = expectedCost d' q := by
    unfold expectedCost
    calc
      _ = ∑ j ∈ S, pushLottery S q j * socialCost d j := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simp [pushLottery, hj])
      _ = ∑ j : S, pushLottery S q j.val * socialCost d j.val :=
        (Finset.sum_coe_sort S (fun j => pushLottery S q j * socialCost d j)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [pushLottery, dif_pos j.property]
        rfl
  obtain ⟨j, hj, hjb⟩ := hs S hS
  rw [hcost]
  apply (hbound d' hd' hcd' ⟨j, hj⟩).trans
  have hnn : 0 ≤ lam θ k ε := hl.1
  exact mul_le_mul_of_nonneg_left hjb (by positivity)

private theorem min_bounds {V C : Type*} [Fintype V] [Fintype C] (E : Election V C)
    (B : BiasedVector C) (j : C) (v : V) :
    0 ≤ minBelow E B j v ∧ minBelow E B j v ≤ B.x j := by
  classical
  unfold minBelow
  constructor
  · exact (Finset.le_inf'_iff _ _).mpr (fun i _ => B.nonneg i)
  · apply Finset.inf'_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩

private theorem bias_bounds {V C : Type*} [Fintype V] [Fintype C]
    (E : Election V C) (B : BiasedVector C) (j : C) (v : V) :
    0 ≤ dStar E B v ∧ B.x j ≤ 2 * dStar E B v + minBelow E B j v := by
  classical
  have h (a b : C) (ha : weakPref E v a b) : B.x a - B.x b ≤ 2 * dStar E B v := by
    unfold dStar
    rw [← mul_assoc, show (2:ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    exact Finset.le_sup'_of_le _ (b := (a, b))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) le_rfl
  constructor
  · linarith [h j j (Or.inl rfl)]
  · rw [add_comm, ← sub_le_iff_le_add]
    unfold minBelow
    apply (Finset.le_inf'_iff _ _).mpr
    intro k hk
    linarith [h j k (Finset.mem_filter.mp hk).2]

private theorem realize_bias {V C : Type*} [Fintype V] [Fintype C]
    (E : Election V C) (B : BiasedVector C) :
    ∃ d : V ⊕ C → V ⊕ C → ℝ, IsPseudometric d ∧ IsConsistent E d ∧
      ∀ j v, d (.inr j) (.inl v) = dB E B j v := by
  classical
  let f : V ⊕ C → V → ℝ := Sum.elim
    (fun v w => if v = w then 0 else dStar E B v + dStar E B w)
    (fun j w => dB E B j w)
  let d := fun a b => dist (f a) (f b)
  have hd (j : C) (v : V) : d (.inr j) (.inl v) = dB E B j v := by
    have h₁ := bias_bounds E B j v
    have h₂ := min_bounds E B j v
    have hn : 0 ≤ dB E B j v := by unfold dB; linarith [h₁.1,h₂.1]
    unfold d
    apply le_antisymm
    · refine (dist_pi_le_iff hn).mpr ?_
      intro w
      rw [Real.dist_eq]
      change |dB E B j w - (if v = w then 0 else dStar E B v + dStar E B w)| ≤ dB E B j v
      split
      · rename_i hv
        subst w
        rw [sub_zero, abs_of_nonneg hn]
      · have h₃ := min_bounds E B j w
        unfold dB
        rw [abs_le]
        constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₃.1,h₃.2]
    · have h := dist_le_pi_dist (f (.inr j)) (f (.inl v)) v
      simpa only [Real.dist_eq, f, Sum.elim_inr, Sum.elim_inl, if_true,
        sub_zero, abs_of_nonneg hn] using h
  refine ⟨d, ⟨fun _ _ => dist_nonneg, fun _ => dist_self _,
    fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩, ?_, hd⟩
  intro v i j hij
  rw [hd, hd, dB, dB]
  apply add_le_add_right
  have hrel (k : C) (hjk : weakPref E v j k) : weakPref E v i k := by
    rcases hjk with rfl | hjk
    · exact Or.inr hij
    · let _ := E.strictTotal v
      exact Or.inr (trans_of (E.prefers v) hij hjk)
  unfold minBelow
  apply (Finset.le_inf'_iff _ _).mpr
  intro k hk
  apply Finset.inf'_le
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel k (Finset.mem_filter.mp hk).2⟩

theorem solution {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (α βt : ℝ) (hα : 0 ≤ α) (hβ0 : 0 < βt)
    (hβ1 : βt < 1 / 2) (hB : IsStronglyConsistent E B α (1 / 2 + βt))
    (k : ℕ) (hk : 7 ≤ k) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc : 1 / ((k : ℝ) + 1) + ε ≤ 2 / (k : ℝ)) (D : C → ℝ)
    (hD : IsRepApxPrunedLottery E ε k (1 / 2 + βt) D) :
    BiasedDistortionAtMost E B D ((1 + 2 * lam (1 / 2 + βt) k ε) * (1 + 4 * α)) := by
  obtain ⟨d, hd, hcd, hx⟩ := realize_bias E B
  have heq (j : C) : socialCost d j = scB E B j := by
    unfold socialCost scB
    simp_rw [hx]
  have ht0 : 1 / 2 < 1 / 2 + βt := by linarith
  have ht1 : 1 / 2 + βt < 1 := by linarith
  have hs (S : Finset C) (hS : IsQuasiKernel (majorityDigraph E (1 / 2 + βt)) S) :
      ∃ j ∈ S, socialCost d j ≤ (1 + 4 * α) * scB E B B.istar := by
    simp_rw [heq]
    exact lemma_7_4_pruning_survivor E B α _ hα ht0 ht1.le hB S hS
  have h := restriction_cost E _ ht0 ht1 k hk ε hε0 hε1 hc D hD d hd hcd _ hs
  unfold expectedCost at h
  simp_rw [heq] at h
  unfold BiasedDistortionAtMost
  rw [mul_assoc]
  exact h
