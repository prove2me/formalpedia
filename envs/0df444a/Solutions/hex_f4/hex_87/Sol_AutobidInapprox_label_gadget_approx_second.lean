-- Prove2me | solution 1 for AutobidInapprox.label_gadget_approx_second
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:57:16.416769+00:00
-- url     : https://prove2.me/submissions/b663b08e-06a5-4654-9b3d-b2fbae512856

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

theorem lga_ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) : 0 ≤ I.highestOther m i j := by
  unfold Instance.highestOther
  exact (Finset.le_fold_max _).2 (Or.inl le_rfl)

theorem lga_bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j := by
  unfold Instance.highestOther
  exact (Finset.le_fold_max _).2 (Or.inr ⟨i', by simpa using h, le_rfl⟩)

theorem lga_sh_mul_le {L : Type} [Fintype L] (m : L → ℝ) (σ : L) (c h : ℝ) (hc : 0 < c)
    (hh : 0 ≤ h) (hle : ∀ σ', σ' ≠ σ → m σ' * c ≤ h) : secondHighest m * c ≤ h := by
  have : secondHighest m ≤ h / c := by
    unfold secondHighest
    refine (Finset.fold_max_le _).2 ⟨div_nonneg hh hc.le, ?_⟩
    intro p hp
    rw [Finset.mem_offDiag] at hp
    rw [le_div_iff₀ hc]
    by_cases h1 : p.1 = σ
    · have h2 : p.2 ≠ σ := by intro h2; exact hp.2.2 (h1.trans h2.symm)
      have := hle p.2 h2
      have := mul_le_mul_of_nonneg_right (min_le_right (m p.1) (m p.2)) hc.le
      linarith
    · have := hle p.1 h1
      have := mul_le_mul_of_nonneg_right (min_le_left (m p.1) (m p.2)) hc.le
      linarith
  have := mul_le_mul_of_nonneg_right this hc.le
  rwa [div_mul_cancel₀ _ hc.ne'] at this

end AutobidInapprox

open AutobidInapprox in
theorem solution {L : Type} [Fintype L] (η M K β : ℝ) (hη : 0 < η)
    (hM : 1 ≤ M) (hK : 0 < K) (hβ : β < 1) (m : L → ℝ) (x : L → Option L → ℝ)
    (h : (labelGadget L η M K).IsApproxEquilibrium β m x) :
    (1 - β) * K * secondHighest m ≤ M * Fintype.card L + K := by
  set G := labelGadget L η M K with hG
  obtain ⟨hmb, hx, _, hsum, hros, _⟩ := h
  have hηK : 0 < η * K := mul_pos hη hK
  -- total value bound
  have hV : ∑ σ, ∑ j, x σ j * G.val σ j ≤ Fintype.card L * (η * M) + η * K := by
    rw [Finset.sum_comm, Fintype.sum_option]
    have hnone : ∑ σ, x σ none * G.val σ none = η * K := by
      simp only [hG, labelGadget, Option.elim_none]
      rw [← Finset.sum_mul, hsum none, one_mul]
    have hsome : ∀ σ', ∑ σ, x σ (some σ') * G.val σ (some σ') ≤ η * M := by
      intro σ'
      calc ∑ σ, x σ (some σ') * G.val σ (some σ') ≤ ∑ σ, x σ (some σ') * (η * M) := by
            apply Finset.sum_le_sum; intro σ _
            apply mul_le_mul_of_nonneg_left _ (hx σ _).1
            simp only [hG, labelGadget, Option.elim_some]
            apply mul_le_mul_of_nonneg_left _ hη.le
            split_ifs <;> linarith
        _ = η * M := by rw [← Finset.sum_mul, hsum, one_mul]
    rw [hnone]
    have := Finset.sum_le_sum (fun σ' (_ : σ' ∈ Finset.univ) => hsome σ')
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  -- total payment bound
  have hP : η * K * secondHighest m ≤ ∑ σ, ∑ j, x σ j * G.highestOther m σ j := by
    have h1 : ∀ σ, x σ none * (η * K * secondHighest m) ≤ ∑ j, x σ j * G.highestOther m σ j := by
      intro σ
      rw [Fintype.sum_option]
      have hrest : 0 ≤ ∑ σ', x σ (some σ') * G.highestOther m σ (some σ') :=
        Finset.sum_nonneg fun σ' _ => mul_nonneg (hx σ _).1 (lga_ho_nonneg G _ _ _)
      have hb : η * K * secondHighest m ≤ G.highestOther m σ none := by
        rw [mul_comm]
        apply lga_sh_mul_le m σ (η * K) _ hηK (lga_ho_nonneg G _ _ _)
        intro σ' hσ'
        have := lga_bid_le_ho G m hσ' none
        simpa [Instance.bid, hG, labelGadget, mul_comm] using this
      have := mul_le_mul_of_nonneg_left hb (hx σ none).1
      linarith
    have := Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => h1 σ)
    rw [← Finset.sum_mul, hsum none, one_mul] at this
    exact this
  -- sum the approximate RoS constraints
  have hR : (1 - β) * ∑ σ, ∑ j, x σ j * G.highestOther m σ j ≤ ∑ σ, ∑ j, x σ j * G.val σ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun σ _ => hros σ
  have h1β : 0 ≤ 1 - β := by linarith
  have key : η * ((1 - β) * K * secondHighest m) ≤ η * (M * Fintype.card L + K) := by
    have := mul_le_mul_of_nonneg_left hP h1β
    nlinarith
  exact le_of_mul_le_mul_left key hη
