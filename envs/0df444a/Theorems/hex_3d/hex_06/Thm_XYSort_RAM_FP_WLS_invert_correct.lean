-- Prove2me | Theorems.hex_3d.hex_06.Thm_XYSort_RAM_FP_WLS_invert_correct
-- name    : XYSort.RAM.FP.WLS.invert_correct
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T09:51:48.901493+00:00
-- url     : https://prove2.me/theorems/3d069fa9-9913-5e17-be92-2c83eb429edf
-- title:
--   A word-RAM implementation of the rounded Schur recursion
-- statement:
--   Let $A$ be the encoded integer matrix on a valid arithmetic board, stored in input slot 7. Assume the recursive size and precision conditions at depth $d$ for the chosen matrix dimension $l$ and bit parameter $b$. The inverse command writes in slot 8 the result
--
--   $$
--   \operatorname{recurseZ}(b,d,l,A).
--   $$
--
--   The execution fits the stated inversion time bound and preserves the board and protected memory. This is the implementation statement for the rounded recursion. The numerical approximation guarantee is used separately.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 20–22, Appendix A.3–A.5 and Claim A.1. The statement records an intermediate step of the formal proof.

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces

namespace XYSort.RAM.FP.WLS
open Stack MS
noncomputable section
variable {C : Arena} {n a l j : ℕ} {A : SquareZ l}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
include tape in
theorem invert_correct (b : Board C (radix P n) n a l s)
    (w : Window C.b (Schur.depth l) A) (arr : Holds C a 7 s A) :
    ∃ z, Timed P X Y (invert C.S C.K) s z (invertTime C l) ∧
      C.Keep s z (C.slot a 7) ∧ Board C (radix P n) n a l z ∧
      Holds C a 8 z (recurseZ C.b (Schur.depth l) l A) := by sorry
end
end XYSort.RAM.FP.WLS
