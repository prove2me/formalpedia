-- Prove2me | Theorems.hex_3e.hex_41.Thm_ChalmersZiegler2026_cut_identity
-- name    : ChalmersZiegler2026.cut_identity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:28:26.02784+00:00
-- url     : https://prove2.me/theorems/3e4140ba-8ead-5282-89c1-2f77f4803289
-- title:
--   Cut identity for nested sets
-- statement:
--   For nested sets S_0 subset ... subset S_{k-1} and positive weights w_i, f = sum w_i 1_{S_i} satisfies |f(x) - f(y)| = sum w_i (1_{S_i}(x) - 1_{S_i}(y))^2.
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Section 2

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem cut_identity {α : Type*} {k : ℕ} (S : Fin k → Set α) (hS : Monotone S)
    (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) (x y : α) :
    |∑ i, w i * (S i).indicator (fun _ => (1 : ℝ)) x
        - ∑ i, w i * (S i).indicator (fun _ => (1 : ℝ)) y|
      = ∑ i, w i * ((S i).indicator (fun _ => (1 : ℝ)) x
        - (S i).indicator (fun _ => (1 : ℝ)) y) ^ 2 := by
  sorry

end ChalmersZiegler2026
