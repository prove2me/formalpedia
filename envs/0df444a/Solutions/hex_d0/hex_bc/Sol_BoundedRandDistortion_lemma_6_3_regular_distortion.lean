-- Prove2me | solution 1 for BoundedRandDistortion.lemma_6_3_regular_distortion
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:13:14.927478+00:00
-- url     : https://prove2.me/submissions/a6f57e01-699b-4d8d-a9c7-53a4916a369b

import Definitions.hex_29.hex_5a.Def_BoundedRandDistortion_IsRepApxPrunedLottery
import Definitions.hex_f1.hex_ad.Def_BoundedRandDistortion_LotteryDistortionAtMost
import Definitions.hex_89.hex_aa.Def_BoundedRandDistortion_lam
import Theorems.hex_d3.hex_6b.Thm_BoundedRandDistortion_corollary_2_9_subset_condition
import Theorems.hex_ec.hex_33.Thm_BoundedRandDistortion_lemma_6_5_mass_bound
import Theorems.hex_8e.hex_4f.Thm_BoundedRandDistortion_claim_A_1_least_lambda

open BoundedRandDistortion

private theorem frac_le {V : Type*} [Fintype V] {P Q : V → Prop} (h : ∀ v, P v → Q v) :
    voterFrac V P ≤ voterFrac V Q := by
  classical
  unfold voterFrac
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro v hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h v (Finset.mem_filter.mp hv).2⟩

theorem solution {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (θ : ℝ) (hreg : IsRegular E θ) (hθ1 : θ ≤ 1)
    (k : ℕ) (hk : 7 ≤ k) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc : 1 / ((k : ℝ) + 1) + ε ≤ 2 / (k : ℝ))
    (D : C → ℝ) (hD : IsRepApxStableKLottery E k ε D) :
    (∀ l : ℝ, IsFeasibleLambda θ k ε l → LotteryDistortionAtMost E D (1 + 2 * l)) ∧
      (θ < 1 → IsLeast {l : ℝ | IsFeasibleLambda θ k ε l} (lam θ k ε)) := by
  classical
  have hne : Nonempty C := by
    by_contra! h
    have hsum := hD.1.2
    simp at hsum
  obtain ⟨c⟩ := hne
  have hθ : 1 / 2 < θ := by simpa [sPair] using hreg c c
  have ht : 0 < θ := by linarith
  refine ⟨?_, fun hh => claim_A_1_least_lambda θ ε k hθ hh hε0 hε1 hk hc⟩
  intro l hl
  apply corollary_2_9_subset_condition E D hD.1 l hl.1
  intro i J hi
  let p := mass D J
  have hp0 : 0 ≤ p := Finset.sum_nonneg (fun j _ => hD.1.1 j)
  have hp1 : p ≤ 1 := by
    rw [← hD.1.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun j _ _ => hD.1.1 j)
  have hcost : ∑ j ∈ J, sPair E i j * D j ≤ θ * p := by
    unfold p mass
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hreg i j).le (hD.1.1 j))
  refine hcost.trans ?_
  rcases hp0.eq_or_lt with hp | hp
  · have hfrac : sCandSet E i J ≤ 1 := by
      unfold sCandSet voterFrac
      rw [div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast Finset.card_le_univ _
    rw [← hp, mul_zero]
    exact mul_nonneg hl.1 (sub_nonneg.mpr hfrac)
  have hh : θ * p ≤ max (l * (1 - θ)) (l * (1 - (1 / ((k : ℝ) + 1) + ε) * (p ^ k)⁻¹)) := by
    have hh := mul_le_mul_of_nonneg_left (hl.2 p ⟨hp, hp1⟩) ht.le
    rwa [mul_max_of_nonneg _ _ ht.le, ← mul_assoc, ← mul_assoc,
      mul_div_cancel₀ _ ht.ne'] at hh
  rcases le_max_iff.mp hh with ha | hb
  · have hJ : J.Nonempty := by
      by_contra h
      simp [p, mass, Finset.not_nonempty_iff_eq_empty.mp h] at hp
    obtain ⟨j, hj⟩ := hJ
    have hij : i ≠ j := by rintro rfl; exact hi hj
    have hbound : sCandSet E i J ≤ sPair E i j := by
      rw [sPair, if_neg hij]
      exact frac_le (fun v hv => hv j hj)
    exact ha.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (hbound.trans (hreg i j).le) 1) hl.1)
  · have hm := lemma_6_5_mass_bound E k ε D hD J i hi hp
    exact hb.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hm 1) hl.1)
