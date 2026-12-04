-- Prove2me | Theorems.hex_14.hex_53.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm_recursion_pad
-- name    : OpenProblems.QEDM032.thin_prod_offline_algorithm_recursion_pad
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-03T19:17:58.785842+00:00
-- url     : https://prove2.me/theorems/1453b7d3-af4c-59f3-b61e-985782706d19
-- title:
--   QED-M032: word-RAM padding of the inner dimension to a power of four
-- statement:
--   **A word-RAM program that pads the inner dimension to a power of four.**
--
--   Let $\varepsilon>0$ and let $K$ be an entry-size exponent.  There are a deterministic word-RAM program $A$ and a constant $C>0$ such that the following holds for every thin-product instance $x$ with $D\ge 2$ and every admissible word size $w$.  Started on the encoding of $x$, the program runs for at most
--   $$
--   \left\lfloor C\cdot \mathrm{scanOps}(N,D,|W|)+C\right\rfloor
--   $$
--   steps, never executes a $\mathtt{halt}$ instruction, and reaches the end of its code for the first time with the encoding of the padded instance $\mathrm{padInst}\,x$ in cells $0,\dots,R_0-1$.  Every word of that output fits in $w$ bits.  All jump targets of $A$ lie inside its code, so the program falls through its end into whatever code follows it.
--
--   The program copies the header and the pair list, zero-fills the new columns of $X$ and rows of $Y$, and writes the padded dimension $4^m$, where $4^{m-1}<D\le 4^m$.  This is the first step of the algorithm of Theorem 5.1: after it, the inner dimension is a power of four, which is the form required by the pruned five-term recursion.  The budget $\mathrm{scanOps}(N,D,|W|)=2(ND+DN+2|W|+4)$ is one linear pass over the input.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, proof of Theorem 5.1, pp. 14-16; building on Majdoddin, arXiv:2610.17420, Sections 3-6 and Lemma 6.1, and Alman-Vassilevska Williams, arXiv:2610.06783, Section 2.4.2 and Lemma 10.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_2d.hex_ce.Def_QED_M032_Linker
import Definitions.hex_5c.hex_f2.Def_QED_M032_Recursion
import Definitions.hex_7d.hex_f9.Def_QED_M032_Padding

namespace OpenProblems.QEDM032

/-- Padding `D` to `4^(padLevel D)` in the word-RAM model: a fixed program that rewrites the
encoding of a thin instance into the encoding of its padded form, within `O(ND + |W|)` steps. -/
theorem thin_prod_offline_algorithm_recursion_pad (ε : ℝ) (hε : 0 < ε) :
    ∀ K : ℕ, ∃ A : WRAlgo, ∃ C : ℝ, 0 < C ∧ WFProgNoHalt A.prog ∧
      ∀ (x : ThinInst ε K), 2 ≤ x.D → ∀ (w : ℕ),
        WROK A.wc (x.enc) w →
        ∃ (t : ℕ) (out : List ℕ),
          t ≤ wrBudget C (scanOps x.N x.D x.pairs.length) ∧
          RunsThrough A.prog w (wrInit w (x.enc)) t out ∧
          out = (padInst x).enc ∧
          ∀ y ∈ out, y < 2 ^ w := by sorry
