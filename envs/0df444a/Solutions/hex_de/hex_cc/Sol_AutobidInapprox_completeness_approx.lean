-- Prove2me | solution 1 for AutobidInapprox.completeness_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:52:22.175501+00:00
-- url     : https://prove2.me/submissions/2e935446-7849-4bde-bcd6-8d04f1fd947f

import Mathlib
import Theorems.hex_55.hex_c8.Thm_AutobidInapprox_edge_revenue_sum_approx
import Theorems.hex_86.hex_0f.Thm_AutobidInapprox_incumbent_welfare_sum_approx
import Definitions.hex_f4.hex_29.Def_AutobidInapprox_LabelCover

noncomputable section
open Classical

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] (L : LabelCover)
    (f₁ : Fin L.a → Fin L.s) (f₂ : Fin L.b → Fin L.s) (hsat : L.numSat f₁ f₂ = L.m)
    (I : Instance N S) (ε β : ℝ)
    (edgeB incB : Fin L.m → N) (c : Fin L.m → Fin L.s → N) (edgeItem incItem : Fin L.m → S)
    (hG : ∀ e, EdgeGadget I ε (edgeB e) (incB e) (c e) (edgeItem e) (incItem e))
    (ℓ₁ : Fin L.a → Fin L.s → N) (ℓ₂ : Fin L.b → Fin L.s → N)
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ : β * (1 + ε) < ε) (hM : 1 + β < I.M)
    (hM2 : β + (1 + ε) / I.M < 1)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (hf₁ : ∀ u, (1 - β) * I.M ≤ m (ℓ₁ u (f₁ u)))
    (hf₂ : ∀ v, (1 - β) * I.M ≤ m (ℓ₂ v (f₂ v)))
    (hAND : ∀ e σ, (1 - β) * I.M ≤ m (ℓ₁ (L.edge e).1 σ) →
      (1 - β) * I.M ≤ m (ℓ₂ (L.edge e).2 (L.proj e σ)) → (1 - β) * I.M ≤ m (c e σ)) :
    (1 - β) * L.m ≤
        ∑ e, x (edgeB e) (edgeItem e) * I.highestOther m (edgeB e) (edgeItem e) ∧
      (1 - (ε + 2 * β) / (1 - β - (1 + ε) / I.M)) * L.m ≤
        ∑ e, ∑ i, x i (incItem e) * I.val i (incItem e) := by
  have hall : ∀ e, L.proj e (f₁ (L.edge e).1) = f₂ (L.edge e).2 := by
    have hfu : Finset.univ.filter
        (fun e => L.proj e (f₁ (L.edge e).1) = f₂ (L.edge e).2) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Fintype.card_fin]
      exact hsat
    intro e
    have : e ∈ Finset.univ.filter
        (fun e => L.proj e (f₁ (L.edge e).1) = f₂ (L.edge e).2) := by
      rw [hfu]; exact Finset.mem_univ e
    exact (Finset.mem_filter.1 this).2
  have hhigh : ∀ e, ∃ σ, (1 - β) * I.M ≤ m (c e σ) := by
    intro e
    refine ⟨f₁ (L.edge e).1, hAND e _ (hf₁ _) ?_⟩
    rw [hall e]
    exact hf₂ _
  obtain ⟨hlo, -⟩ := edge_revenue_sum_approx I ε β 0 edgeB incB c edgeItem incItem hG hε
    le_rfl hβ m x h
  obtain ⟨hwlo, -⟩ := incumbent_welfare_sum_approx I ε β 0 edgeB incB c edgeItem incItem hG hε
    hβ0 hβ hM hM2 le_rfl (by nlinarith) m x h
  simp only [hhigh, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at hlo hwlo
  exact ⟨hlo, hwlo⟩
