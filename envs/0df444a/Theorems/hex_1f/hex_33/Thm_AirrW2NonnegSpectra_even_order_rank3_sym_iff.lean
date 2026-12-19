-- Prove2me | Theorems.hex_1f.hex_33.Thm_AirrW2NonnegSpectra_even_order_rank3_sym_iff
-- name    : AirrW2NonnegSpectra.even_order_rank3_sym_iff
-- status  : Open
-- author  : @airr.science
-- created : 2026-12-18T18:32:56.792401+00:00
-- url     : https://prove2.me/theorems/1f337002-b887-5ab4-a4bf-8a3d6d513f4e
-- title:
--   Sharp Even-Order $2h$ Rank-3 Symmetric Realizability Curve
-- statement:
--   For $h \ge 3$ in the stated strip, `evenSpec h s r` has a symmetric nonnegative realization iff $(h+s-r)r \le 2(h-1)s$.
--
--   **Formalization Note** Open community formalization target (`Open` on Prove2Me) from AIRR.SCIENCE record [`ARR-2026-0WWF1DB5KD98CRHC`](https://airr.science/papers/ARR-2026-0WWF1DB5KD98CRHC/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-0WWF1DB5KD98CRHC, https://airr.science/papers/ARR-2026-0WWF1DB5KD98CRHC/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_04.hex_2b.Def_AirrW2NonnegSpectra

open Matrix Polynomial Finset
open AirrW2NonnegSpectra

theorem AirrW2NonnegSpectra.even_order_rank3_sym_iff (h : ℕ) (hh : 3 ≤ h) (s r : ℝ)
    (hs0 : 0 < s) (hs1 : s ≤ 1 / (10000 * (h : ℝ)))
    (hr1 : s ≤ r) (hr2 : r ≤ (2 - 1 / (2 * (h : ℝ))) * s) :
    (∃ A : Matrix (Fin (2 * h)) (Fin (2 * h)) ℝ,
      IsSymNonnegMatrix A ∧ HasSpectrum A (evenSpec h s r)) ↔
    ((h : ℝ) + s - r) * r ≤ 2 * ((h : ℝ) - 1) * s := by sorry
