-- Prove2me | solution 1 for RobustQueueRatio.SPStability.theorem_6_adjugate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:06:54.222566+00:00
-- url     : https://prove2.me/submissions/06eb72f2-e58c-44b1-9a56-26493715a2ea

import Mathlib
open Matrix

namespace AdjSeg

theorem det_seg {J : ℕ} (B₁ B₂ : Matrix (Fin J) (Fin J) ℝ) (k : Fin J)
    (hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j) (t : ℝ) :
    (t • B₁ + (1 - t) • B₂).det = t * B₁.det + (1 - t) * B₂.det := by
  have h1 : t • B₁ + (1 - t) • B₂ =
      B₂.updateCol k (t • (fun r => B₁ r k) + (1 - t) • (fun r => B₂ r k)) := by
    ext r c
    by_cases hc : c = k
    · subst hc; simp
    · simp [hc, hcol r c hc]; ring
  have h2 : B₂.updateCol k (fun r => B₁ r k) = B₁ := by
    ext r c
    by_cases hc : c = k
    · subst hc; simp
    · simp [hc, hcol r c hc]
  rw [h1, det_updateCol_add, det_updateCol_smul, det_updateCol_smul, h2, updateCol_eq_self]

theorem adj_seg {J : ℕ} (B₁ B₂ : Matrix (Fin J) (Fin J) ℝ) (k : Fin J)
    (hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j) (t : ℝ) :
    (t • B₁ + (1 - t) • B₂).adjugate = t • B₁.adjugate + (1 - t) • B₂.adjugate := by
  ext i j
  simp only [adjugate_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hc' : ∀ r c, c ≠ k → (B₁.updateRow j (Pi.single i 1)) r c =
      (B₂.updateRow j (Pi.single i 1)) r c := by
    intro r c hc
    by_cases hr : r = j
    · subst hr; simp
    · simp [hr, hcol r c hc]
  have h1 : (t • B₁ + (1 - t) • B₂).updateRow j (Pi.single i 1) =
      t • (B₁.updateRow j (Pi.single i 1)) + (1 - t) • (B₂.updateRow j (Pi.single i 1)) := by
    ext r c
    by_cases hr : r = j
    · subst hr; simp; ring
    · simp [hr]
  rw [h1, det_seg _ _ k hc' t]

end AdjSeg

theorem solution {J : ℕ} (B₁ B₂ : Matrix (Fin J) (Fin J) ℝ) (k : Fin J)
    (hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j) (t : ℝ) :
    (t • B₁ + (1 - t) • B₂).det = t * B₁.det + (1 - t) * B₂.det ∧
      (t • B₁ + (1 - t) • B₂).adjugate = t • B₁.adjugate + (1 - t) • B₂.adjugate :=
  ⟨AdjSeg.det_seg B₁ B₂ k hcol t, AdjSeg.adj_seg B₁ B₂ k hcol t⟩
