-- Prove2me | Theorems.hex_39.hex_96.Thm_Sublemma_MO_mo_253095
-- name    : Sublemma.MO.mo_253095
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:18:53.225586+00:00
-- url     : https://prove2.me/theorems/3996910e-a4b6-53a3-832d-2d96487d42db
-- title:
--   Square orthogonal designs in dimensions two, four and eight
-- statement:
--   For $n\in\{2,4,8\}$ construct indices $s_{ij}$ and signs $\sigma_{ij}\in\{-1,1\}$ so that $M_{ij}=\sigma_{ij}x_{s_{ij}}$ satisfies $MM^T=(\sum_j x_j^2)I$ for all real vectors $x$.
-- source:
--   https://mathoverflow.net/questions/253095

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_253095 : ∀ n ∈ ({2, 4, 8} : Finset ℕ),
    ∃ (s : Fin n → Fin n → Fin n) (σ : Fin n → Fin n → ℤ),
      (∀ i j, σ i j = 1 ∨ σ i j = -1) ∧
      ∀ (x : Fin n → ℝ) (i k : Fin n),
        ∑ j, ((σ i j : ℝ) * x (s i j)) * ((σ k j : ℝ) * x (s k j)) =
          if i = k then ∑ j, x j ^ 2 else 0 := by sorry
end Sublemma.MO
