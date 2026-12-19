-- Prove2me | solution 1 for AutobidInapprox.label_gadget_approx_spread
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:41:58.573182+00:00
-- url     : https://prove2.me/submissions/7082bd6e-594b-40d4-98b2-f6056663f806

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

open AutobidInapprox in
theorem solution {L : Type} [Fintype L] (η M K β : ℝ) (hη : 0 < η)
    (hM : 1 ≤ M) (hK : 0 < K) (hβ0 : 0 ≤ β) (hβ : β < 1) (m : L → ℝ) (x : L → Option L → ℝ)
    (h : (labelGadget L η M K).IsApproxEquilibrium β m x) (hlow : ∀ σ, m σ < (1 - β) * M) :
    ∀ σ σ', (1 - β) * m σ' ≤ m σ := by
  set G := labelGadget L η M K with hG
  obtain ⟨hmb, hx, htop, hsum, hros, hpace⟩ := h
  have hGM : G.M = M := rfl
  have hb_none : ∀ σ, G.bid m σ none = m σ * (η * K) := by
    intro σ; simp [Instance.bid, hG, labelGadget]
  have hb_some : ∀ σ τ, G.bid m σ (some τ) = m σ * (η * (if σ = τ then M else 1)) := by
    intro σ τ; simp [Instance.bid, hG, labelGadget]
  have hv_some : ∀ σ τ, G.val σ (some τ) = η * (if σ = τ then M else 1) := by
    intro σ τ; simp [hG, labelGadget]
  have h1β : 0 < 1 - β := by linarith
  -- nobody wins a positive fraction of another bidder's own item
  have hcross : ∀ σ τ, σ ≠ τ → x σ (some τ) = 0 := by
    intro σ τ hne
    by_contra hpos
    have hp : 0 < x σ (some τ) := lt_of_le_of_ne (hx σ _).1 (Ne.symm hpos)
    have k := htop σ (some τ) hp τ
    rw [hb_some, hb_some, if_pos rfl, if_neg hne, mul_one] at k
    have hmτ := (hmb τ).1
    have hlowσ := hlow σ
    have e1 : (1 - β) * M ≤ (1 - β) * M * m τ := by
      have := mul_le_mul_of_nonneg_left hmτ (mul_nonneg h1β.le (by linarith : (0:ℝ) ≤ M))
      linarith
    have e2 : η * m σ < η * ((1 - β) * M * m τ) := mul_lt_mul_of_pos_left (by linarith) hη
    nlinarith
  intro σ σ'
  by_contra hc
  rw [not_le] at hc
  -- σ wins no fraction of the shared item
  have hnone : x σ none = 0 := by
    by_contra hpos
    have hp : 0 < x σ none := lt_of_le_of_ne (hx σ _).1 (Ne.symm hpos)
    have k := htop σ none hp σ'
    rw [hb_none, hb_none] at k
    have : m σ * (η * K) < (1 - β) * (m σ' * (η * K)) := by
      have := mul_lt_mul_of_pos_right hc (mul_pos hη hK)
      linarith
    linarith
  -- σ wins its own item fully
  have hown : x σ (some σ) = 1 := by
    have hs := hsum (some σ)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ)] at hs
    have : ∑ τ ∈ Finset.univ.erase σ, x τ (some σ) = 0 :=
      Finset.sum_eq_zero fun τ hτ => hcross τ σ (Finset.ne_of_mem_erase hτ)
    linarith
  -- value and payment of σ
  have hval : ∑ j, x σ j * G.val σ j = η * M := by
    rw [Fintype.sum_option, hnone, zero_mul, zero_add,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
    have : ∑ τ ∈ Finset.univ.erase σ, x σ (some τ) * G.val σ (some τ) = 0 :=
      Finset.sum_eq_zero fun τ hτ => by
        rw [hcross σ τ (Ne.symm (Finset.ne_of_mem_erase hτ)), zero_mul]
    rw [this, hown, one_mul, hv_some, if_pos rfl, add_zero]
  have hpay : ∑ j, x σ j * G.highestOther m σ j = G.highestOther m σ (some σ) := by
    rw [Fintype.sum_option, hnone, zero_mul, zero_add,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
    have : ∑ τ ∈ Finset.univ.erase σ, x σ (some τ) * G.highestOther m σ (some τ) = 0 :=
      Finset.sum_eq_zero fun τ hτ => by
        rw [hcross σ τ (Ne.symm (Finset.ne_of_mem_erase hτ)), zero_mul]
    rw [this, hown, one_mul, add_zero]
  -- the price on σ's own item is below η (1 - β) M
  have hho : G.highestOther m σ (some σ) < η * ((1 - β) * M) := by
    have hc0 : 0 < η * ((1 - β) * M) := mul_pos hη (mul_pos h1β (by linarith))
    unfold Instance.highestOther
    refine (Finset.fold_max_lt _).2 ⟨hc0, ?_⟩
    intro τ hτ
    have hne : τ ≠ σ := Finset.ne_of_mem_erase hτ
    rw [hb_some, if_neg hne, mul_one]
    have := mul_lt_mul_of_pos_left (hlow τ) hη
    linarith
  -- maximal pacing applies, contradiction
  have hmne : m σ ≠ G.M := by
    rw [hGM]; intro he; have := hlow σ; nlinarith
  have hp := hpace σ hmne
  rw [hval, hpay] at hp
  have h2 : (1 + β) * G.highestOther m σ (some σ) < (1 + β) * (η * ((1 - β) * M)) :=
    mul_lt_mul_of_pos_left hho (by linarith)
  have h3 : (1 + β) * (η * ((1 - β) * M)) ≤ η * M := by
    have : 0 ≤ β * β * (η * M) := mul_nonneg (mul_nonneg hβ0 hβ0) (by nlinarith)
    nlinarith
  linarith
