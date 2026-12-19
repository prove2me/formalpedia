-- Prove2me | solution 1 for AutobidInapprox.gadget_welfare_soundness_param_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:11:23.918469+00:00
-- url     : https://prove2.me/submissions/dc4c1ace-7d51-45d7-ad70-355d9f58bcab

import Mathlib
import Theorems.hex_06.hex_25.Thm_AutobidInapprox_gadget_welfare_soundness_approx

noncomputable section
open Classical

theorem gwsp_min_bound (β ε δ δLC M : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβε : β ≤ ε)
    (hδLC : 0 ≤ δLC) (hMpos : 0 < M) (hq : (1 + δ) / M ≤ δLC) :
    1 - min 1 ((1 - β) ^ 2 * ((1 + ε) / (1 + β) - (1 + δ) / M)) ≤ 2 * β + δLC := by
  have hr : 1 ≤ (1 + ε) / (1 + β) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  set a := (1 + ε) / (1 + β) - (1 + δ) / M with ha
  have hin : 1 - δLC ≤ a := by rw [ha]; linarith
  have hsq0 : 0 ≤ (1 - β) ^ 2 := sq_nonneg _
  have hsq1 : (1 - β) ^ 2 ≤ 1 := by nlinarith
  have hsq2 : 1 - 2 * β ≤ (1 - β) ^ 2 := by nlinarith
  have hlow : 1 - 2 * β - δLC ≤ (1 - β) ^ 2 * a := by
    rcases le_or_gt 0 a with h0 | h0
    · rcases le_or_gt δLC 1 with h1 | h1
      · nlinarith [mul_le_mul_of_nonneg_right hsq2 (by linarith : (0:ℝ) ≤ 1 - δLC),
          mul_le_mul_of_nonneg_left hin hsq0, mul_nonneg hβ0 hδLC]
      · nlinarith [mul_nonneg hsq0 h0]
    · nlinarith [mul_le_mul_of_nonneg_right hsq1 (by linarith : (0:ℝ) ≤ -a)]
  rcases le_total 1 ((1 - β) ^ 2 * a) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] (L : LabelCover)
    (δLC : ℝ) (hδLC : 0 ≤ δLC) (hL : L.AtMostSat δLC) (I : Instance N S) (ε ε' β δ : ℝ)
    (edgeB incB : Fin L.m → N) (c : Fin L.m → Fin L.s → N) (edgeItem incItem : Fin L.m → S)
    (hG : ∀ e, EdgeGadget I ε (edgeB e) (incB e) (c e) (edgeItem e) (incItem e))
    (ℓ₁ : Fin L.a → Fin L.s → N) (ℓ₂ : Fin L.b → Fin L.s → N)
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ : β * (1 + ε) < ε) (hM : 1 + β < I.M)
    (hM2 : β + (1 + ε) / I.M < 1) (hδ : 0 ≤ δ) (hMδ : (1 + β) * (1 + δ) < (1 + ε) * I.M)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (hgap : 1 + ε' < (1 - β) * I.M) (hβε : β ≤ ε)
    (hMLC : 1 + δ ≤ δLC * I.M) (hMLC' : 1 + ε ≤ δLC * I.M)
    (hd₁ : ∀ u σ, m (ℓ₁ u σ) ≤ 1 + ε' ∨ (1 - β) * I.M ≤ m (ℓ₁ u σ))
    (hd₂ : ∀ v σ, m (ℓ₂ v σ) ≤ 1 + ε' ∨ (1 - β) * I.M ≤ m (ℓ₂ v σ))
    (hu₁ : ∀ u σ σ', σ ≠ σ' → (1 - β) * I.M ≤ m (ℓ₁ u σ) → m (ℓ₁ u σ') ≤ 1 + ε')
    (hu₂ : ∀ v σ σ', σ ≠ σ' → (1 - β) * I.M ≤ m (ℓ₂ v σ) → m (ℓ₂ v σ') ≤ 1 + ε')
    (hAND : ∀ e σ, (m (ℓ₁ (L.edge e).1 σ) ≤ 1 + ε' ∨ m (ℓ₂ (L.edge e).2 (L.proj e σ)) ≤ 1 + ε') →
      m (c e σ) ≤ 1 + δ) :
    ∑ e, (∑ i, x i (edgeItem e) * I.val i (edgeItem e) +
        ∑ i, x i (incItem e) * I.val i (incItem e)) ≤
      (1 + ε + 2 * β + 3 * δLC) * L.m := by
  have hw := gadget_welfare_soundness_approx L δLC hδLC hL I ε ε' β δ edgeB incB c edgeItem incItem
    hG ℓ₁ ℓ₂ hε hβ0 hβ hM hM2 hδ hMδ m x h hgap hd₁ hd₂ hu₁ hu₂ hAND
  have hMpos : 0 < I.M := by linarith
  have hβ1 : β < 1 := by nlinarith
  have hq : (1 + δ) / I.M ≤ δLC := by rw [div_le_iff₀ hMpos]; linarith
  have hq' : (1 + ε) / I.M ≤ δLC := by rw [div_le_iff₀ hMpos]; linarith
  have hmin := gwsp_min_bound β ε δ δLC I.M hβ0 hβ1 hβε hδLC hMpos hq
  have hm : (0 : ℝ) ≤ L.m := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hmin hq') hm]
