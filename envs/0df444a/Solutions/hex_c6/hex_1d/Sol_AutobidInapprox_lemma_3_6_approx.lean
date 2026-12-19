-- Prove2me | solution 1 for AutobidInapprox.lemma_3_6_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:51:28.8224+00:00
-- url     : https://prove2.me/submissions/d3b843c1-4f4b-4a84-83fd-bd40fc1aa226

import Mathlib
import Theorems.hex_1e.hex_eb.Thm_AutobidInapprox_lemma_3_6
import Theorems.hex_7d.hex_16.Thm_AutobidInapprox_exact_is_approx_equilibrium
import Theorems.hex_cb.hex_61.Thm_AutobidInapprox_label_gadget_approx_first
import Theorems.hex_f4.hex_87.Thm_AutobidInapprox_label_gadget_approx_second

noncomputable section
open Classical

open AutobidInapprox in
theorem solution {L : Type} [Fintype L] (η M K β : ℝ) (hη : 0 < η) (hM : 1 ≤ M)
    (hK : 0 < K) (hβ0 : 0 ≤ β) (hβ : β < 1) (hL : 2 ≤ Fintype.card L) :
    (∀ σ : L, ∃ x : L → Option L → ℝ,
      (labelGadget L η M K).IsApproxEquilibrium β (fun σ' => if σ' = σ then M else 1) x) ∧
    ∀ (m : L → ℝ) (x : L → Option L → ℝ), (labelGadget L η M K).IsApproxEquilibrium β m x →
      (∀ σ, (1 - β) ^ 2 * (Fintype.card L + K) * m σ ≤ M * Fintype.card L + K) ∨
      ((∃ σ, (1 - β) * M ≤ m σ) ∧
        (1 - β) * K * secondHighest m ≤ M * Fintype.card L + K) := by
  constructor
  · intro σ
    have : Nonempty L := ⟨σ⟩
    obtain ⟨x, hx⟩ := (lemma_3_6 η M K hη hM hK).1 σ
    have hV : (labelGadget L η M K).Valid := by
      refine ⟨?_, hM, fun _ => le_rfl, fun _ _ => le_rfl⟩
      intro i j
      simp only [labelGadget]
      apply mul_nonneg hη.le
      cases j with
      | none => simp only [Option.elim_none]; exact hK.le
      | some τ => simp only [Option.elim_some]; split_ifs <;> linarith
    have hNR : (labelGadget L η M K).NoReserve := ⟨fun _ => rfl, fun _ _ => rfl⟩
    exact ⟨x, exact_is_approx_equilibrium _ hV hNR β hβ0 _ _ hx⟩
  · intro m x h
    by_cases hlow : ∀ σ, m σ < (1 - β) * M
    · exact Or.inl (label_gadget_approx_first η M K β hη hM hK hβ0 hβ hL m x h hlow)
    · push Not at hlow
      exact Or.inr ⟨hlow, label_gadget_approx_second η M K β hη hM hK hβ m x h⟩
