-- Prove2me | solution 1 for MindUploadLiterature.Covariance.difference_skew
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:10:52.537542+00:00
-- url     : https://prove2.me/submissions/2e0b42a3-e27a-4eea-973f-c9abeb3eab54

import Mathlib.Tactic.Abel
import Definitions.hex_d9.hex_78.Def_MLF_Covariance
open scoped BigOperators

open MindUploadLiterature.Covariance
theorem solution (n : ℕ) (A A₀ S Q : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.transpose = S) (h₀ : Balance A₀ S Q) :
    Balance A S Q ↔ (((A - A₀) * S).transpose = -((A - A₀) * S)) := by
  unfold Balance at h₀ ⊢
  rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, hS, eq_neg_iff_add_eq_zero]
  have h : S * A.transpose - S * A₀.transpose + (A * S - A₀ * S) =
      (A * S + S * A.transpose + Q) - (A₀ * S + S * A₀.transpose + Q) := by abel
  rw [h, h₀, sub_zero]
