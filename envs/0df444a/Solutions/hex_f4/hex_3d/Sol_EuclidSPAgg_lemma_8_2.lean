-- Prove2me | solution 1 for EuclidSPAgg.lemma_8_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:26:47.474042+00:00
-- url     : https://prove2.me/submissions/bb9cf69b-5cc3-4ea2-b45e-165e4909f628

import Mathlib
import Definitions.hex_e9.hex_e4.Def_EuclidSPAgg_IsStrategyproof
import Definitions.hex_f3.hex_dd.Def_EuclidSPAgg_menu
import Definitions.hex_88.hex_fd.Def_EuclidSPAgg_AR
open RBMSensitivity (E)
open EuclidSPAgg

lemma EuclidSPAgg_aux_SC_nonneg {n d : ℕ} (x : Fin n → E d) (y : E d) : 0 ≤ SC x y :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma EuclidSPAgg_aux_OPT_le {n d : ℕ} (x : Fin n → E d) (y : E d) : OPT x ≤ SC x y :=
  ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact EuclidSPAgg_aux_SC_nonneg x z⟩ y

lemma EuclidSPAgg_aux_OPT_nonneg {n d : ℕ} (x : Fin n → E d) : 0 ≤ OPT x :=
  Real.iInf_nonneg fun y => EuclidSPAgg_aux_SC_nonneg x y

lemma EuclidSPAgg_aux_one_le_ratioAt {n d : ℕ} (f : Mech n d) (x : Fin n → E d) :
    1 ≤ ratioAt f x := by
  unfold ratioAt
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_top
  · rw [ENNReal.one_le_ofReal]
    have hpos : 0 < OPT x := lt_of_le_of_ne (EuclidSPAgg_aux_OPT_nonneg x) (Ne.symm h1)
    rw [one_le_div hpos]
    exact EuclidSPAgg_aux_OPT_le x _

lemma EuclidSPAgg_aux_AR_bound {n d : ℕ} (f : Mech n d) (R : ℝ) (hAR : AR f ≤ ENNReal.ofReal R)
    (x : Fin n → E d) (b : E d) : 1 ≤ R ∧ SC x (f x) ≤ R * SC x b := by
  have hr : ratioAt f x ≤ ENNReal.ofReal R := le_trans (le_iSup (fun x => ratioAt f x) x) hAR
  have h1 : 1 ≤ R := by
    have := le_trans (EuclidSPAgg_aux_one_le_ratioAt f x) hr
    rwa [ENNReal.one_le_ofReal] at this
  refine ⟨h1, ?_⟩
  have hb := EuclidSPAgg_aux_OPT_le x b
  have hb0 := EuclidSPAgg_aux_SC_nonneg x b
  unfold ratioAt at hr
  split_ifs at hr with h2 h3
  · rw [h3]; positivity
  · exact absurd hr (by simp)
  · rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at hr
    have hpos : 0 < OPT x := lt_of_le_of_ne (EuclidSPAgg_aux_OPT_nonneg x) (Ne.symm h2)
    rw [div_le_iff₀ hpos] at hr
    nlinarith

lemma EuclidSPAgg_aux_menu_fix {n d : ℕ} (f : Mech n d) (hSP : IsStrategyproof f) (i : Fin n)
    (x : Fin n → E d) (y : E d) (hy : y ∈ menu f i x) : f (Function.update x i y) = y := by
  obtain ⟨a, rfl⟩ := hy
  have := hSP i x (f (Function.update x i a)) a
  simp only [sub_self, norm_zero] at this
  have h0 := le_antisymm this (norm_nonneg _)
  rw [norm_eq_zero, sub_eq_zero] at h0
  exact h0.symm

lemma EuclidSPAgg_aux_menu_closed {n d : ℕ} (f : Mech n d) (hSP : IsStrategyproof f) (i : Fin n)
    (x : Fin n → E d) : IsClosed (menu f i x) := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  refine ⟨y, ?_⟩
  have : ‖y - f (Function.update x i y)‖ ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [Metric.mem_closure_iff] at hy
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hy ε hε
    have := hSP i x y b
    rw [dist_eq_norm] at hb
    linarith
  have h0 := le_antisymm this (norm_nonneg _)
  rw [norm_eq_zero, sub_eq_zero] at h0
  exact h0.symm

theorem solution (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) (f : Mech n d) (hSP : IsStrategyproof f)
    (R : ℝ) (hAR : AR f = ENNReal.ofReal R) (hR : R < (n : ℝ) - 1) :
    (∀ (i : Fin n) (x : Fin n → E d) (y : E d), y ∈ menu f i x → ∀ b : E d,
        ‖y - b‖ ≤ (R + 1) / ((n : ℝ) - 1 - R) * ∑ j ∈ Finset.univ.erase i, ‖x j - b‖) ∧
      ∀ (i : Fin n) (x : Fin n → E d), IsCompact (menu f i x) := by
  have main : ∀ (i : Fin n) (x : Fin n → E d) (y : E d), y ∈ menu f i x → ∀ b : E d,
        ‖y - b‖ ≤ (R + 1) / ((n : ℝ) - 1 - R) * ∑ j ∈ Finset.univ.erase i, ‖x j - b‖ := by
    intro i x y hy b
    have hfix := EuclidSPAgg_aux_menu_fix f hSP i x y hy
    obtain ⟨h1, h2⟩ := EuclidSPAgg_aux_AR_bound f R hAR.le (Function.update x i y) b
    rw [hfix] at h2
    have e1 : SC (Function.update x i y) y = ∑ j ∈ Finset.univ.erase i, ‖x j - y‖ := by
      unfold SC
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [Function.update_self, sub_self, norm_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have e2 : SC (Function.update x i y) b = ‖y - b‖ + ∑ j ∈ Finset.univ.erase i, ‖x j - b‖ := by
      unfold SC
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have e3 : ∑ j ∈ Finset.univ.erase i, (‖y - b‖ - ‖x j - b‖) ≤
        ∑ j ∈ Finset.univ.erase i, ‖x j - y‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      have := norm_sub_le_norm_sub_add_norm_sub y (x j) b
      rw [norm_sub_rev y (x j)] at this
      linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)] at e3
    rw [e1, e2] at h2
    have hpos : 0 < (n : ℝ) - 1 - R := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    push_cast at e3
    nlinarith
  refine ⟨main, fun i x => ?_⟩
  refine Metric.isCompact_of_isClosed_isBounded (EuclidSPAgg_aux_menu_closed f hSP i x) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨(R + 1) / ((n : ℝ) - 1 - R) * ∑ j ∈ Finset.univ.erase i, ‖x j - 0‖, fun y hy => ?_⟩
  have := main i x y hy 0
  rw [sub_zero] at this
  exact this
