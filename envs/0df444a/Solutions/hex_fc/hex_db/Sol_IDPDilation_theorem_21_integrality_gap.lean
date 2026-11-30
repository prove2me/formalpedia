-- Prove2me | solution 1 for IDPDilation.theorem_21_integrality_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:02:46.738347+00:00
-- url     : https://prove2.me/submissions/775143e9-3119-4e83-a402-8213a391ee36

import Mathlib

theorem solution :
    ∃ (YR : Matrix (Fin 1) (Fin 1) ℝ) (YZ : Matrix (Fin 1) (Fin 1) ℤ) (bstar : Fin 1 → ℝ)
      (uR : Fin 1 → ℝ),
      (∃ (xR : Fin 1 → ℝ) (xZ : Fin 1 → ℤ), 0 ≤ xR ∧ xR ≤ uR ∧
        YR.mulVec xR + (YZ.map (Int.cast : ℤ → ℝ)).mulVec (fun j => (xZ j : ℝ)) = bstar) ∧
      ¬ ∃ (y : Fin 1 → ℤ) (xZ : Fin 1 → ℤ),
        (fun i => (y i : ℝ)) + (YZ.map (Int.cast : ℤ → ℝ)).mulVec (fun j => (xZ j : ℝ)) = bstar := by
  refine ⟨1, 0, fun _ => 1 / 2, fun _ => 1, ⟨fun _ => 1 / 2, fun _ => 0, ?_, ?_, ?_⟩, ?_⟩
  · intro i; simp only [Pi.zero_apply]; norm_num
  · intro i; norm_num
  · funext i; simp
  · rintro ⟨y, xZ, h⟩
    have h0 := congrFun h 0
    simp at h0
    have : (2 : ℝ) * (y 0 : ℝ) = 1 := by linarith
    have h2 : (2 * y 0 : ℤ) = 1 := by exact_mod_cast this
    omega
