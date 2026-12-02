-- Prove2me | Theorems.hex_43.hex_87.Thm_SparseSDP_TwoSided_sampleCat_correct
-- name    : SparseSDP.TwoSided.sampleCat_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T14:58:42.088186+00:00
-- url     : https://prove2.me/theorems/4387a85f-6b22-54f5-b6c9-7ca18803eef9
-- title:
--   Cumulative-weight sampling: distribution and charged scan cost
-- statement:
--   Let $w_0,\ldots,w_{k-1}$ be nonnegative weights with positive total $W$. The concrete cumulative-weight scan, started at any fixed tape cursor and operation counter, samples an index with distribution
--
--   $$
--   \Pr[J=j]=\frac{w_j}{W}.
--   $$
--
--   It consumes one tape slot and charges at most $4k+2$ operations on every tape. This verifies the sampling rule used for the constraint player and for squared-coordinate sampling in Algorithm 7. The uniform endpoint $1$, where the implementation returns its fallback index, has measure zero.
-- source:
--   Brandão, Dalzell, Gilyén, Vasconcelos, Solving Sparse SDPs in Sublinear Time, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/197.pdf, Section 2.3, p. 16, Eqs. (26)–(27), Algorithm 7 lines 8 and 14. General nonnegative weights express the same cumulative-weight scan; the exact charge refines its O(k) bound.

import Mathlib
import Definitions.hex_6e.hex_21.Def_SparseSDP_TwoSided_Prog
open Matrix MeasureTheory

theorem SparseSDP.TwoSided.sampleCat_correct {k : ℕ} [NeZero k]
    (w : SparseSDP.TwoSided.Vec k) (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i) (cur cnt : ℕ) :
    (∀ tape : SparseSDP.TwoSided.Tape,
      ((SparseSDP.TwoSided.sampleCat w).exec tape cur cnt).1.2 = cur + 1 ∧
      ((SparseSDP.TwoSided.sampleCat w).exec tape cur cnt).2 ≤ cnt + 4 * k + 2) ∧
    ∀ j, SparseSDP.TwoSided.tapeLaw
      {tape | ((SparseSDP.TwoSided.sampleCat w).exec tape cur cnt).1.1 = j} =
      ENNReal.ofReal (w j / ∑ i, w i) := by sorry
