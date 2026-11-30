-- Prove2me | Theorems.hex_04.hex_d0.Thm_MathlibGap_exists_normal_form
-- name    : MathlibGap.exists_normal_form
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-28T18:09:22.753242+00:00
-- url     : https://prove2.me/theorems/04d0b163-5e0e-4adb-87db-0d56dd090023
-- title:
--   A full-row-rank matrix has an invertible completion to $[I_k\ 0]$
-- statement:
--   Let $C$ be a $k \times (k+l)$ matrix of rank $k$. Then there is an invertible $(k+l) \times (k+l)$ matrix $P$ with
--
--   $$
--   CP = \begin{pmatrix} I_k & 0 \end{pmatrix}.
--   $$

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace MathlibGap

theorem exists_normal_form (k l : ℕ) (C : Matrix (Fin k) (Fin (k + l)) ℝ) (hC : C.rank = k) :
    ∃ P : Matrix (Fin (k + l)) (Fin (k + l)) ℝ, IsUnit P ∧
      C * P = Matrix.of fun i j => if j = Fin.castAdd l i then 1 else 0 := by sorry

end MathlibGap
