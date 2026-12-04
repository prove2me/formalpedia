-- Prove2me | Theorems.hex_46.hex_3b.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm_recursion_padded_core_recursion
-- name    : OpenProblems.QEDM032.thin_prod_offline_algorithm_recursion_padded_core_recursion
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-03T22:58:51.199733+00:00
-- url     : https://prove2.me/theorems/463bed70-3920-50f9-aee0-c9d87d20d6e9
-- title:
--   QED-M032: recursion phase of the padded pruned five-term recursion
-- statement:
--   **Recursion phase of the arithmetic core of the padded pruned five-term recursion.**
--
--   Let $\varepsilon,c,y,\gamma$ satisfy the hypotheses of `thin_prod_offline_construction`: $\varepsilon>0$, $c>1$, $0<y<1$, $f(y)<0$, $b_c(y)<0$, $0<\gamma$, $\gamma<-\max\{f(y),b_c(y)\}/(2\ln 2)$ and $A(c)+\gamma\ln 2<(\ln 2)/\varepsilon$.  For every entry-size exponent $K$ there are a well-formed word-RAM program $A$ and a constant $C>0$ such that the following holds for every padded instance $x$, every word size $w$, every list $e$ with `QEDIsSetup c x e`, and every configuration $s$ satisfying `ReadyInput A.wc w e s`.  The program halts within
--   $$
--   \left\lfloor C\left(4\,\mathrm{leafOps}(c,y,N,D)+\mathrm{encodingOps}(c,N,D)+\mathrm{setupOps}(c,N,D,|W|)\right)+C\right\rfloor
--   $$
--   steps and outputs the requested entries of $XY$ in the prescribed order.
--
--   Starting from the banded layout and the encodings of the two re-indexing maps, the program computes the $2m+1$ band encodings of the strings, and for every tile runs the pruned recursion of Alman and Vassilevska Williams, Section 2.4.2, on the $2L$ levels with the five-term partial-product tensor, returning the product at every visited leaf and copying the requested answers down.  The good sets supplied by the setup phase guarantee that every index of a squared run is read exactly once, which is the correctness of the five-term tensor.  The budget is the leaf, encoding and setup profile with the layout share removed: together with the setup child it adds up to $4\,\mathrm{leafOps}+\mathrm{encodingOps}+2\,\mathrm{setupOps}$, the budget of `thin_prod_offline_algorithm_recursion_padded_core`.
--
--   **Formalization Note** The child is strictly weaker than the parent target: it assumes the banded layout and the re-indexing maps as its input and has a smaller budget.  The degenerate case $D=1$ is included through the disjunct of `QEDIsSetup` that makes $e$ the banded layout alone; the recursion then runs on the single level.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, proof of Theorem 5.1, pp. 14-16; building on Majdoddin, arXiv:2610.17420, Sections 3-6 and Lemma 4.1, and Alman-Vassilevska Williams, arXiv:2610.06783, Section 2.4.2 and Lemma 10.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_2d.hex_ce.Def_QED_M032_Linker
import Definitions.hex_5c.hex_f2.Def_QED_M032_Recursion
import Definitions.hex_7d.hex_f9.Def_QED_M032_Padding
import Definitions.hex_82.hex_13.Def_QED_M032_Banded
import Definitions.hex_55.hex_2e.Def_QED_M032_Setup

namespace OpenProblems.QEDM032

/-- The recursion phase of the arithmetic core: given the banded layout and the encodings of the
re-indexing maps, a well-formed program computes the band encodings, runs the pruned five-term
recursion on the `2L` levels and outputs the requested entries within the recursion profile. -/
theorem thin_prod_offline_algorithm_recursion_padded_core_recursion
    (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∀ K : ℕ, ∃ A : WRAlgo, ∃ C : ℝ, 0 < C ∧ WFProg A.prog ∧
      ∀ (x : PadInst ε K) (w : ℕ) (e : List ℕ) (s : WRCfg),
        QEDIsSetup c x e →
        ReadyInput A.wc w e s →
        ∃ out : List ℕ,
          RunsFrom A.prog w s
            (wrBudget C (4 * leafOps c y x.N x.D + encodingOps c x.N x.D +
              setupOps c x.N x.D x.pairs.length)) out ∧
          (PadProd ε K).Correct x out := by sorry
