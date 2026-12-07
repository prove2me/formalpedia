-- Prove2me | solution 1 for AvoidPlast.claim_4_5_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:34:32.507289+00:00
-- url     : https://prove2.me/submissions/4eddd58a-e179-4855-bde2-5eaeed801273

import Mathlib
import Definitions.hex_55.hex_19.Def_AvoidPlast_relDist
import Definitions.hex_78.hex_fa.Def_AvoidPlast_composedPoly

set_option autoImplicit false

open AvoidPlast in
theorem solution {F : Type} [Field F] [Fintype F] (w n m₁ m₂ : ℕ)
    (hw : (w : ℝ) ≤ 3 * Real.logb 2 n) (code : F → Fin w → Bool)
    (hcode : Function.Injective code) (xt : (Fin m₁ → F) → F)
    (y ys : Fin (m₁ + 1) → (Fin m₂ → F) → F) (δ : ℝ)
    (hclose : relDist (fun a : Fin (m₁ + 1) × (Fin m₂ → F) × Fin w => code (y a.1 a.2.1) a.2.2)
      (fun a => code (ys a.1 a.2.1) a.2.2) ≤ δ) :
    relDist (fun a : (Fin m₂ → F) × Fin w => code (composedPoly xt y a.1) a.2)
      (fun a => code (composedPoly xt ys a.1) a.2) ≤
      ((m₁ : ℝ) + 1) * (3 * Real.logb 2 n) * δ := by
  classical
  set Ny := (Finset.univ.filter fun a : Fin (m₁ + 1) × (Fin m₂ → F) × Fin w =>
    code (y a.1 a.2.1) a.2.2 ≠ code (ys a.1 a.2.1) a.2.2) with hNy
  set Np := (Finset.univ.filter fun a : (Fin m₂ → F) × Fin w =>
    code (composedPoly xt y a.1) a.2 ≠ code (composedPoly xt ys a.1) a.2) with hNp
  set Bad := (Finset.univ.filter fun z : Fin m₂ → F => ∃ i, y i z ≠ ys i z) with hBad
  set Q := Fintype.card (Fin m₂ → F) with hQ
  have hQpos : 0 < Q := Fintype.card_pos
  have hy : relDist (fun a : Fin (m₁ + 1) × (Fin m₂ → F) × Fin w => code (y a.1 a.2.1) a.2.2)
      (fun a => code (ys a.1 a.2.1) a.2.2) = (Ny.card : ℝ) / ((m₁ + 1 : ℕ) * (Q * w) : ℕ) := by
    unfold relDist
    simp only [Fintype.card_prod, Fintype.card_fin]
    congr 2
  have hp : relDist (fun a : (Fin m₂ → F) × Fin w => code (composedPoly xt y a.1) a.2)
      (fun a => code (composedPoly xt ys a.1) a.2) = (Np.card : ℝ) / ((Q * w : ℕ)) := by
    unfold relDist
    simp only [Fintype.card_prod, Fintype.card_fin]
    congr 2
  have h1 : Np.card ≤ Bad.card * w := by
    have hsub : Np ⊆ Bad ×ˢ (Finset.univ : Finset (Fin w)) := by
      intro a ha
      simp only [hNp, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [Finset.mem_product, Finset.mem_univ, and_true, hBad, Finset.mem_filter, true_and]
      by_contra hcon
      push Not at hcon
      apply ha
      have : composedPoly xt y a.1 = composedPoly xt ys a.1 := by
        simp only [composedPoly, hcon]
      rw [this]
    calc Np.card ≤ (Bad ×ˢ (Finset.univ : Finset (Fin w))).card := Finset.card_le_card hsub
      _ = Bad.card * w := by simp
  have h2 : Bad.card ≤ Ny.card := by
    have hex : ∀ z : Fin m₂ → F, z ∈ Bad → ∃ (i : Fin (m₁ + 1)) (b : Fin w),
        code (y i z) b ≠ code (ys i z) b := by
      intro z hz
      simp only [hBad, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨i, hi⟩ := hz
      obtain ⟨b, hb⟩ := Function.ne_iff.1 (fun h => hi (hcode h))
      exact ⟨i, b, hb⟩
    have hsub : Bad ⊆ Ny.image (fun a => a.2.1) := by
      intro z hz
      obtain ⟨i, b, hb⟩ := hex z hz
      exact Finset.mem_image.2 ⟨(i, z, b), by simp [hNy, hb], rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hδ : 0 ≤ δ := le_trans (by unfold relDist; positivity) hclose
  rw [hp]
  rw [hy] at hclose
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQpos
  rcases Nat.eq_zero_or_pos w with hw0 | hw0
  · have : Np.card = 0 := by
      have h0 : Bad.card * w = 0 := by simp [hw0]
      omega
    rw [this, Nat.cast_zero, zero_div]
    have h3 : (0 : ℝ) ≤ 3 * Real.logb 2 n := le_trans (Nat.cast_nonneg w) hw
    exact mul_nonneg (mul_nonneg (by positivity) h3) hδ
  · have hwr : (0 : ℝ) < w := by exact_mod_cast hw0
    have hNyle : (Ny.card : ℝ) ≤ δ * (((m₁ : ℝ) + 1) * (Q * w)) := by
      have hpos : (0 : ℝ) < (((m₁ + 1 : ℕ) * (Q * w) : ℕ) : ℝ) := by
        push_cast; positivity
      have := (div_le_iff₀ hpos).1 hclose
      push_cast at this
      exact this
    have h1r : (Np.card : ℝ) ≤ Bad.card * w := by exact_mod_cast h1
    have h2r : (Bad.card : ℝ) ≤ Ny.card := by exact_mod_cast h2
    rw [Nat.cast_mul, div_le_iff₀ (by positivity)]
    calc (Np.card : ℝ) ≤ Bad.card * w := h1r
      _ ≤ Ny.card * w := by gcongr
      _ ≤ δ * (((m₁ : ℝ) + 1) * (Q * w)) * w := by gcongr
      _ = ((m₁ : ℝ) + 1) * w * δ * (Q * w) := by ring
      _ ≤ ((m₁ : ℝ) + 1) * (3 * Real.logb 2 n) * δ * (Q * w) := by gcongr

