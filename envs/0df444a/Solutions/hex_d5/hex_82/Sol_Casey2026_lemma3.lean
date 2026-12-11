-- Prove2me | solution 1 for Casey2026.lemma3
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:19:23.476118+00:00
-- url     : https://prove2.me/submissions/5791ac55-e644-4561-98f4-d31d4b3a15ec

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

set_option autoImplicit false

open Casey2026

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (E : Election V C) (W : Finset C) :
    Supports E (uniformBPI E W) W ∧
      ∀ P, Supports E P W →
        (∀ i, bpiPot (uniformBPI E W) W i ≤ bpiPot P W i) ∧
        ∀ c, bpiPower E (uniformBPI E W) W c ≤ bpiPower E P W c := by
  classical
  have hpay : ∀ (i : V) (c : C), (uniformBPI E W).pay i c =
      if c ∈ E.approves i ∩ W then 1 / ((sat E W i : ℚ) + 1) else 0 := fun i c => rfl
  have hrem : ∀ i : V, (uniformBPI E W).rem i = 1 / ((sat E W i : ℚ) + 1) := fun i => rfl
  have hpos : ∀ i : V, (0 : ℚ) < (sat E W i : ℚ) + 1 := by
    intro i; positivity
  have hmaxU : ∀ i : V, maxPay (uniformBPI E W) W i ≤ 1 / ((sat E W i : ℚ) + 1) := by
    intro i
    unfold maxPay
    rw [Finset.fold_max_le]
    constructor
    · apply div_nonneg zero_le_one
      exact add_nonneg (Nat.cast_nonneg _) zero_le_one
    · intro c _hc
      rw [hpay]
      split_ifs
      · exact le_rfl
      · apply div_nonneg zero_le_one
        exact add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hpotU : ∀ i : V, bpiPot (uniformBPI E W) W i = 1 / ((sat E W i : ℚ) + 1) := by
    intro i
    unfold bpiPot
    rw [hrem]
    exact max_eq_left (hmaxU i)
  have hsuppU : Supports E (uniformBPI E W) W := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c
      rw [hpay]
      split_ifs <;> positivity
    · intro i
      rw [hrem]
      positivity
    · intro i
      apply Finset.sum_eq_zero
      intro c hc
      rw [hpay]
      rw [Finset.mem_filter] at hc
      rw [if_neg]
      intro hmem
      exact hc.2 (Finset.mem_inter.mp hmem).1
    · intro i
      rw [hrem]
      have hsum : (∑ c, (uniformBPI E W).pay i c) =
          (sat E W i : ℚ) * (1 / ((sat E W i : ℚ) + 1)) := by
        have hstep : (∑ c, (uniformBPI E W).pay i c) =
            ∑ c, (if c ∈ E.approves i ∩ W then 1 / ((sat E W i : ℚ) + 1) else 0) :=
          Finset.sum_congr rfl (fun c _ => hpay i c)
        rw [hstep, ← Finset.sum_filter]
        have h2 : Finset.univ.filter (fun c => c ∈ E.approves i ∩ W) = E.approves i ∩ W := by
          ext c
          simp
        rw [h2, Finset.sum_const, nsmul_eq_mul]
        rfl
      rw [hsum]
      have hne : ((sat E W i : ℚ) + 1) ≠ 0 := ne_of_gt (hpos i)
      field_simp
      ring
    · intro c hc
      apply Finset.sum_eq_zero
      intro i _
      rw [hpay, if_neg]
      intro hmem
      exact hc (Finset.mem_inter.mp hmem).2
  refine ⟨hsuppU, ?_⟩
  intro P hP
  obtain ⟨hpaynn, hremnn, hunapp, htot, hlose⟩ := hP
  have hmin : ∀ i : V, 1 / ((sat E W i : ℚ) + 1) ≤ bpiPot P W i := by
    intro i
    have hremle : P.rem i ≤ bpiPot P W i := le_max_left _ _
    have hpayle : ∀ c ∈ W, P.pay i c ≤ bpiPot P W i := by
      intro c hc
      have h1 : P.pay i c ≤ maxPay P W i := by
        unfold maxPay
        rw [Finset.le_fold_max]
        exact Or.inr ⟨c, hc, le_refl _⟩
      exact le_trans h1 (le_max_right _ _)
    have hpay0 : ∀ c : C, c ∉ E.approves i ∩ W → P.pay i c = 0 := by
      intro c hc
      by_cases hcA : c ∈ E.approves i
      · have hcW : c ∉ W := by
          intro hmem
          exact hc (Finset.mem_inter.mpr ⟨hcA, hmem⟩)
        have hsum0 := hlose c hcW
        have := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (f := fun j => P.pay j c) (by intro j _; exact hpaynn j c)).mp hsum0 i (Finset.mem_univ i)
        exact this
      · have hsum0 := hunapp i
        have hmem : c ∈ Finset.univ.filter (fun c => c ∉ E.approves i) := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ c, hcA⟩
        have := (Finset.sum_eq_zero_iff_of_nonneg
          (s := Finset.univ.filter (fun c => c ∉ E.approves i))
          (f := fun c => P.pay i c) (by intro c _; exact hpaynn i c)).mp hsum0 c hmem
        exact this
    have hsumW : (∑ c, P.pay i c) = ∑ c ∈ E.approves i ∩ W, P.pay i c := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro c _ hc
      exact hpay0 c hc
    have hsumle : (∑ c ∈ E.approves i ∩ W, P.pay i c) ≤ (sat E W i : ℚ) * bpiPot P W i := by
      have hle : (∑ c ∈ E.approves i ∩ W, P.pay i c) ≤
          ∑ _c ∈ E.approves i ∩ W, bpiPot P W i := by
        apply Finset.sum_le_sum
        intro c hc
        exact hpayle c (Finset.mem_inter.mp hc).2
      refine le_trans hle (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      rfl
    have hone : (1 : ℚ) ≤ ((sat E W i : ℚ) + 1) * bpiPot P W i := by
      have ht := htot i
      rw [hsumW] at ht
      have : (1 : ℚ) ≤ bpiPot P W i + (sat E W i : ℚ) * bpiPot P W i := by
        rw [← ht]
        exact add_le_add hremle hsumle
      linarith [this]
    rw [div_le_iff₀ (hpos i)]
    calc (1 : ℚ) ≤ ((sat E W i : ℚ) + 1) * bpiPot P W i := hone
      _ = bpiPot P W i * ((sat E W i : ℚ) + 1) := by ring
  constructor
  · intro i
    rw [hpotU]
    exact hmin i
  · intro c
    unfold bpiPower
    apply Finset.sum_le_sum
    intro i _
    rw [hpotU]
    exact hmin i
