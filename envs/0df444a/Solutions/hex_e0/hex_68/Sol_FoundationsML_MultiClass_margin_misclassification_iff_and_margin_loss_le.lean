-- Prove2me | solution 1 for FoundationsML.MultiClass.margin_misclassification_iff_and_margin_loss_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:41:21.971351+00:00
-- url     : https://prove2.me/submissions/3bb161c1-3a04-4520-8643-e5f84cb38e22

import Definitions.hex_9c.hex_12.Def_FoundationsML_MultiClass_EmpiricalMarginLoss_v2

open FoundationsML.MultiClass

theorem solution {X Y : Type*} [Fintype Y] [Nontrivial Y] {m : ℕ}
    (h : X × Y → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (S : Fin m → X) (f : X → Y) :
    (∀ (x : X) (y : Y), MarginFunction h x y ≤ 0 ↔ ∃ y', y' ≠ y ∧ h (x, y) ≤ h (x, y')) ∧
    EmpiricalMarginLoss ρ S f h ≤
      (1 / (m : ℝ)) * ∑ i, (if MarginFunction h (S i) (f (S i)) ≤ ρ then (1 : ℝ) else 0) := by
  constructor
  · intro x y
    have hfin : ((fun y' : Y => h (x, y')) '' {y' : Y | y' ≠ y}).Finite :=
      (Set.toFinite _).image _
    obtain ⟨z, hz⟩ := exists_ne y
    have hne : ((fun y' : Y => h (x, y')) '' {y' : Y | y' ≠ y}).Nonempty := ⟨_, z, hz, rfl⟩
    have hbdd := hfin.bddAbove
    unfold MarginFunction
    constructor
    · intro hle
      obtain ⟨v, ⟨y', hy', rfl⟩, hv⟩ := hfin.exists_maximal hne
      have hmax : sSup ((fun y' : Y => h (x, y')) '' {y' : Y | y' ≠ y}) = h (x, y') := by
        apply le_antisymm
        · apply csSup_le hne
          rintro _ ⟨w, hw, rfl⟩
          by_contra hlt
          push_neg at hlt
          exact absurd (hv ⟨w, hw, rfl⟩ hlt.le) (not_le.2 hlt)
        · exact le_csSup hbdd ⟨y', hy', rfl⟩
      exact ⟨y', hy', by rw [hmax] at hle; linarith⟩
    · rintro ⟨y', hy', hle⟩
      have := le_csSup hbdd ⟨y', hy', rfl⟩
      simp only at this
      linarith
  · unfold EmpiricalMarginLoss
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun i _ => ?_
    unfold MarginLossFunction
    split_ifs with h1 h2 h3 h3 h2 <;> first | norm_num | linarith | skip
    all_goals
      first
      | (rw [sub_le_self_iff]; positivity)
      | (have : (0:ℝ) ≤ MarginFunction h (S i) (f (S i)) / ρ := by
            push_neg at *; exact div_nonneg (by linarith) hρ.le
         linarith)
      | (exfalso; push_neg at *; linarith)
