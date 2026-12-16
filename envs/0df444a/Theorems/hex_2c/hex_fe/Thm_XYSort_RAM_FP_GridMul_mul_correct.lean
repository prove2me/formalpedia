-- Prove2me | Theorems.hex_2c.hex_fe.Thm_XYSort_RAM_FP_GridMul_mul_correct
-- name    : XYSort.RAM.FP.GridMul.mul_correct
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T09:49:15.072567+00:00
-- url     : https://prove2.me/theorems/2cfe7bf6-2458-5fb2-8de0-b0b6b2bcdf29
-- title:
--   Multiplying two packed integer grids on the word RAM
-- statement:
--   Fix a bilinear scheme $S$, a precision base $K$, dimension depth $d$ and precision depth $m$. Suppose the machine stores compatible $x\times y$ and $y\times z$ integer matrices $A,B$ in the specified input grids with width $K^m$, and the word, dimension and workspace bounds hold. The command writes an output grid representing
--
--   $$
--   C_{ij}=\sum_{r=1}^y A_{ir}B_{rj}
--   $$
--
--   within the prescribed operation count for $S,K,d,m$. It preserves memory outside the scratch region and output cells, as well as the protected registers. This permits the command to be used inside a larger sequence of matrix operations.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 21–22, Appendix A.5. The statement records an intermediate step of the formal proof.

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces

namespace XYSort.RAM.FP.GridMul
open XYSort.Fast MS FM.Multi
variable {S : Scheme} {n K d m x y z u : ℕ} {a b o : Grid}
  {A : Matrix (Fin x) (Fin y) ℤ} {B : Matrix (Fin y) (Fin z) ℤ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem mul_correct (base : Base n s) (args : Args s S K d m x y z a b o u)
    (h : Room S K d m x y z a b o u (radix P n)) (arr : a.Holds s (K^m) A)
    (brr : b.Holds s (K^m) B) :
    ∃ t≤cost S K d m, ∃ v, Exec P X Y tape (mul S K) s t v ∧ Stable s v 79 ∧
      (∀ k, k<u ∨ u+size S K d m≤k →
        (∀ (i : Fin x) (j : Fin z), k<o.atCell i j ∨ o.atCell i j+K^m≤k) → v.mem k=s.mem k) ∧
      o.Holds v (K^m) (A*B) := by sorry
end XYSort.RAM.FP.GridMul
