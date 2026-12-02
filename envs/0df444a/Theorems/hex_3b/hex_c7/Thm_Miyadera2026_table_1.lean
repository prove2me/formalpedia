-- Prove2me | Theorems.hex_3b.hex_c7.Thm_Miyadera2026_table_1
-- name    : Miyadera2026.table_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:33:43.881831+00:00
-- url     : https://prove2.me/theorems/3bc73487-5cbf-545d-9d27-2079f714b4c8
-- title:
--   Table 1: other teachers
-- statement:
--   For $7\le n\le60$: the pattern is the unique optimal strategy for the weights $d^2$ and $2^d$ except at $n=11$, where the unique optimum is $TTFTTFTTFTT$; for the weight $\mathbf 1[d\ge3]$ except at $n=10$, where questions $4$ and $5$ are ties and the other questions follow the pattern; and for odd $9\le n\le59$ the pattern is the unique optimum for the weight $\mathbf 1[d=1]$. Questions are counted from $0$ in Lean: question $i$ below is the paper's question $i+1$.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Remark 6.4 and Table 1 (Section 8)

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem table_1 :
    (∀ n, 7 ≤ n → n ≤ 60 → n ≠ 11 →
      IsUniqueOptimal (fun d => (d : ℝ) ^ 2) n (pattern n) ∧
      IsUniqueOptimal (fun d => (2 : ℝ) ^ d) n (pattern n)) ∧
    IsUniqueOptimal (fun d => (d : ℝ) ^ 2) 11 ![true, true, false, true, true, false, true, true,
      false, true, true] ∧
    IsUniqueOptimal (fun d => (2 : ℝ) ^ d) 11 ![true, true, false, true, true, false, true, true,
      false, true, true] ∧
    (∀ n, 7 ≤ n → n ≤ 60 → n ≠ 10 →
      IsUniqueOptimal (fun d => if 3 ≤ d then 1 else 0) n (pattern n)) ∧
    (Dw (fun d => if 3 ≤ d then 1 else 0) 10 4 = 0 ∧ Dw (fun d => if 3 ≤ d then 1 else 0) 10 5 = 0 ∧
      ∀ i : Fin 10, i ≠ 4 → i ≠ 5 →
        (pattern 10 i = true → 0 < Dw (fun d => if 3 ≤ d then 1 else 0) 10 i) ∧
        (pattern 10 i = false → Dw (fun d => if 3 ≤ d then 1 else 0) 10 i < 0)) ∧
    (∀ n, 9 ≤ n → n ≤ 59 → n % 2 = 1 →
      IsUniqueOptimal (fun d => if d = 1 then 1 else 0) n (pattern n)) := by sorry

end Miyadera2026
