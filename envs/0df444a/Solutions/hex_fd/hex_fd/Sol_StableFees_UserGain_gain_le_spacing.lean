-- Prove2me | solution 1 for StableFees.UserGain.gain_le_spacing
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:47:30.881055+00:00
-- url     : https://prove2.me/submissions/34596f4b-c1f2-4fef-9df4-480f605d9900

import Mathlib
import Definitions.hex_3e.hex_f6.Def_StableFees_UserGain_Model

open StableFees.UserGain

theorem solution (K m : ℕ) (hK : 2 ≤ K) (hm : K ≤ m)
    (Vbar v : ℝ) (hVbar : 0 < Vbar) (hv : v ∈ Set.Icc 0 Vbar)
    (x : Fin m → ℝ) (hx : ∀ j, x j ∈ Set.Icc 0 Vbar) :
    0 ≤ gain K Vbar v x ∧
    gain K Vbar v x ≤ kthHighest x (K - 1) - kthHighest x K ∧
    (0 < gain K Vbar v x → kthHighest x K ≤ v) := by
  have hpq : kthHighest x K ≤ kthHighest x (K - 1) := by
    unfold kthHighest
    apply csSup_le_csSup
    · refine ⟨Vbar, fun t ht => ?_⟩
      simp only [Set.mem_ofPred_eq] at ht
      have : 0 < (Finset.univ.filter (fun j => t ≤ x j)).card := by omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp this
      simp only [Finset.mem_filter] at hj
      exact hj.2.trans (hx j).2
    · refine ⟨0, ?_⟩
      simp only [Set.mem_ofPred_eq]
      rw [Finset.filter_true_of_mem (fun j _ => (hx j).1), Finset.card_univ, Fintype.card_fin]
      exact hm
    · intro t ht
      simp only [Set.mem_ofPred_eq] at ht ⊢
      omega
  set p := kthHighest x K
  set q := kthHighest x (K - 1)
  have hbound : ∀ b : ℝ, payoff K v b x ≤ max 0 (v - p) := by
    intro b
    unfold payoff
    split_ifs with h
    · have : p ≤ min b q := le_min h.le hpq
      exact le_max_of_le_right (by linarith)
    · exact le_max_left _ _
  have hbdd : BddAbove (Set.range fun b : Set.Icc (0 : ℝ) Vbar => payoff K v (b : ℝ) x) :=
    ⟨max 0 (v - p), by rintro _ ⟨b, rfl⟩; exact hbound b⟩
  have hge : payoff K v v x ≤ ⨆ b : Set.Icc (0 : ℝ) Vbar, payoff K v (b : ℝ) x :=
    le_ciSup hbdd ⟨v, hv⟩
  have hle : (⨆ b : Set.Icc (0 : ℝ) Vbar, payoff K v (b : ℝ) x) ≤ max 0 (v - p) := by
    have : Nonempty (Set.Icc (0 : ℝ) Vbar) := ⟨⟨0, le_refl 0, hVbar.le⟩⟩
    exact ciSup_le fun b => hbound b
  have hup : gain K Vbar v x ≤ max 0 (v - p) - payoff K v v x := by
    unfold gain; linarith
  have hnn : 0 ≤ gain K Vbar v x := by unfold gain; linarith
  refine ⟨hnn, ?_, ?_⟩
  · refine hup.trans ?_
    unfold payoff
    split_ifs with h
    · rw [max_eq_right (by linarith)]
      have := min_le_right v q
      linarith
    · rw [max_eq_left (by linarith)]
      linarith
  · intro hpos
    by_contra h
    push Not at h
    have : payoff K v v x = 0 := by unfold payoff; rw [if_neg (by linarith)]
    rw [this, max_eq_left (by linarith)] at hup
    linarith
