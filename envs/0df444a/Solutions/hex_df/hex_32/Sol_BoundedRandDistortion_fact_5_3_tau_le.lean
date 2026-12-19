-- Prove2me | solution 1 for BoundedRandDistortion.fact_5_3_tau_le
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:24:52.677218+00:00
-- url     : https://prove2.me/submissions/83024b61-21b0-4f53-b753-8e95e1f1b387

import Definitions.hex_f1.hex_ad.Def_BoundedRandDistortion_LotteryDistortionAtMost
import Definitions.hex_87.hex_2d.Def_BoundedRandDistortion_BiasedVector
import Theorems.hex_df.hex_9c.Thm_BoundedRandDistortion_fact_2_7_star

import Definitions.hex_0b.hex_67.Def_BoundedRandDistortion_IsRepApxMaximalLottery
import Definitions.hex_dc.hex_e6.Def_BoundedRandDistortion_tau
import Theorems.hex_8b.hex_49.Thm_BoundedRandDistortion_theorem_4_1_support_ml_distortion

open BoundedRandDistortion MeasureTheory

private theorem frac_compl {V : Type*} [Fintype V] [Nonempty V] (P : V → Prop) :
    1 - voterFrac V P = voterFrac V (fun v => ¬ P v) := by
  classical
  unfold voterFrac
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff (by positivity), one_mul, add_comm]
  have h := @Finset.card_filter_add_card_filter_not V Finset.univ P
    (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)
  rw [Finset.card_univ] at h
  exact_mod_cast h.symm

private theorem mean_tail {V : Type*} [Fintype V] (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    IntegrableOn (fun t => voterFrac V (fun v => t < f v)) (Set.Ioi (0 : ℝ)) ∧
    (∫ t in Set.Ioi (0 : ℝ), voterFrac V (fun v => t < f v)) =
      (∑ v, f v) / Fintype.card V := by
  classical
  let g (v : V) := (Set.Ioo 0 (f v)).indicator (fun _ => (1 : ℝ))
  have hg (v : V) : Integrable (g v) := by
    exact (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (by simp [Real.volume_Ioo]))
  have hF : (Set.Ioi (0:ℝ)).indicator (fun t => voterFrac V (fun v => t < f v)) =
      fun t => (∑ v, g v t) / Fintype.card V := by
    funext t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), voterFrac]
      have hs : (∑ v, g v t) = ((Finset.univ.filter (fun v => t < f v)).card : ℝ) := by
        simpa only [g, Set.indicator, Set.mem_Ioo, ht, true_and] using
          (Finset.sum_boole (R := ℝ) (fun v => t < f v) Finset.univ)
      rw [hs]
    · simp [Set.indicator, ht, g]
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioi, hF]
    exact (integrable_finsetSum _ (fun i _ => hg i)).div_const _
  rw [← integral_indicator measurableSet_Ioi, hF, integral_div,
    integral_finsetSum _ (fun i _ => hg i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw [integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le (hf i)]
  simp

private theorem min_bounds {V C : Type*} [Fintype V] [Fintype C] (E : Election V C)
    (B : BiasedVector C) (j : C) (v : V) :
    0 ≤ minBelow E B j v ∧ minBelow E B j v ≤ B.x j := by
  classical
  unfold minBelow
  constructor
  · exact (Finset.le_inf'_iff _ _).mpr (fun i _ => B.nonneg i)
  · apply Finset.inf'_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩

private theorem score_identity {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) :
    Rint E B = 2 * scB E B B.istar := by
  classical
  have hnon (v : V) : 0 ≤ 2 * dStar E B v := by
    unfold dStar
    rw [← mul_assoc, show (2:ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    exact Finset.le_sup'_of_le _ (b := (B.istar, B.istar))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩) (le_of_eq (sub_self _).symm)
  have hi (v : V) : dB E B B.istar v = dStar E B v := by
    obtain ⟨hn, hu⟩ := min_bounds E B B.istar v
    rw [B.zero_at] at hu
    rw [dB, le_antisymm hu hn, add_zero]
  unfold Rint
  calc
    _ = ∫ t in Set.Ioi (0:ℝ), voterFrac V (fun v => t < 2 * dStar E B v) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      rw [rFun, ← fact_2_7_star E B t (Set.mem_Ioi.mp ht).le, frac_compl]
      simp only [not_le]
    _ = _ := by
      rw [(mean_tail (fun v => 2 * dStar E B v) hnon).2, ← Finset.mul_sum, scB, mul_div_assoc]
      simp_rw [hi]

private theorem istar_min_below {V C : Type*} [Fintype V] [Fintype C]
    (E : Election V C) (B : BiasedVector C) (v : V) :
    minBelow E B B.istar v = 0 := by
  obtain ⟨hl, hu⟩ := min_bounds E B B.istar v
  rw [B.zero_at] at hu
  exact le_antisymm hu hl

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

private theorem support_costs {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (δ : ℝ) (D : C → ℝ)
    (hD : IsRepApxMaximalLottery E δ D) (j : C) (hj : D j ≠ 0) :
    scB E B j - scB E B B.istar ≤ 4 * Rint E B ∧ B.x j ≤ 5 * Rint E B := by
  obtain ⟨d, hd, hcd, hx⟩ := realize_bias E B
  have heq (k : C) : socialCost d k = scB E B k := by
    unfold socialCost scB
    simp_rw [hx]
  obtain ⟨M, hM, hsub⟩ := hD.2.1
  have hpos := lt_of_le_of_ne ((Exists.choose hM).1 j) (Ne.symm (hsub j hj))
  have hcost := theorem_4_1_support_ml_distortion.2 E M hM j hpos d hd hcd B.istar
  rw [heq, heq] at hcost
  have h0 : 0 ≤ scB E B B.istar := by
    rw [← heq, socialCost]
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => hd.1 _ _)) (by positivity)
  have hupper : B.x j ≤ scB E B B.istar + scB E B j := by
    unfold scB
    rw [← add_div, le_div_iff₀ (by positivity), ← Finset.sum_add_distrib]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
      (show B.x j ≤ dB E B B.istar v + dB E B j v by
        rw [dB, dB, istar_min_below]
        linarith [(bias_bounds E B j v).2]))
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm (B.x j)] using hsum
  rw [score_identity]
  have hmul := mul_le_mul_of_nonneg_right theorem_4_1_support_ml_distortion.{0,0}.1.le h0
  constructor <;> linarith

private theorem base_nonneg {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) : 0 ≤ Rint E B := by
  rw [score_identity, scB]
  refine mul_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg ?_) (by positivity))
  intro v _
  rw [dB, istar_min_below, add_zero]
  exact (bias_bounds E B B.istar v).1

theorem solution {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (ε : ℝ) (hε0 : 0 ≤ ε) (D : C → ℝ)
    (hD : IsRepApxMaximalLottery E (ε ^ 2) D) :
    tau B D ε ≤ 5 * Rint E B := by
  classical
  have h : tailMass B D (5 * Rint E B) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    by_contra hne
    exact (not_lt_of_ge (support_costs E B _ D hD j hne).2) (Finset.mem_filter.mp hj).2
  apply csInf_le
  · exact ⟨0, fun _ ht => ht.1⟩
  · exact ⟨mul_nonneg (by norm_num) (base_nonneg E B), h.le.trans hε0⟩
