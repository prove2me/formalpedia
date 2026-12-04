-- Prove2me | Theorems.hex_01.hex_04.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm_recursion_padded
-- name    : OpenProblems.QEDM032.thin_prod_offline_algorithm_recursion_padded
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-03T19:17:48.483528+00:00
-- url     : https://prove2.me/theorems/0104e39c-749d-545e-a888-ec7a9206997e
-- title:
--   QED-M032: pruned five-term recursion on a padded instance
-- statement:
--   **The pruned five-term recursion on a padded instance.**
--
--   Let $\varepsilon,c,y,\gamma$ satisfy the hypotheses of `thin_prod_offline_construction`: $\varepsilon>0$, $c>1$, $0<y<1$, $f(y)<0$, $b_c(y)<0$, $0<\gamma$, $\gamma<-\max\{f(y),b_c(y)\}/(2\ln 2)$ and $A(c)+\gamma\ln 2<(\ln 2)/\varepsilon$.  For every entry-size exponent $K$ there are a deterministic word-RAM program $A$ and a constant $C>0$, with $A$ well formed in the usual sense, such that the following holds for every padded instance $x$ with $D$ a power of four and $D\le 4N^\varepsilon$, every word size $w$, and every configuration $s$ satisfying the calling convention `ReadyInput A.wc w x.enc s`.  The program halts within
--   $$
--   \left\lfloor C\left(4\,\mathrm{leafOps}(c,y,N,D)+2\,\mathrm{encodingOps}(c,N,D)+2\,\mathrm{setupOps}(c,N,D,|W|)\right)+C\right\rfloor
--   $$
--   steps and outputs the requested entries of $XY$ in the prescribed order.
--
--   The program computes the $2m+1$ band encodings, and for every tile runs the pruned recursion of Alman and Vassilevska Williams, Section 2.4.2, on the $2L$ levels with the five-term partial-product tensor, returning the product at every visited leaf and copying the requested answers down.  The factors $4,2,2$ are the constant overheads of the leaf recursion, the band encodings and the setup; the calling convention only fixes the input cells and register $0$, so the program initializes its own registers and scratch space.  Correctness is that of the five-term tensor, which computes exactly the requested entries.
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

/-- The pruned five-term recursion on a padded instance: for `D` a power of four, a fixed program
computes the requested entries within the recursion and encoding profile.  The program starts from
any configuration that has the input in the first cells and its length in register `0`; it
initializes its own registers and scratch space. -/
theorem thin_prod_offline_algorithm_recursion_padded (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∀ K : ℕ, ∃ A : WRAlgo, ∃ C : ℝ, 0 < C ∧ WFProg A.prog ∧
      ∀ (x : PadInst ε K) (w : ℕ) (s : WRCfg),
        ReadyInput A.wc w x.enc s →
        ∃ out : List ℕ,
          RunsFrom A.prog w s
            (wrBudget C (4 * leafOps c y x.N x.D + 2 * encodingOps c x.N x.D +
              2 * setupOps c x.N x.D x.pairs.length)) out ∧
          (PadProd ε K).Correct x out := by sorry
