-- Prove2me | Theorems.hex_01.hex_1a.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm_d1
-- name    : OpenProblems.QEDM032.thin_prod_offline_algorithm_d1
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-12-03T17:55:20.467202+00:00
-- url     : https://prove2.me/theorems/011a33f8-29e1-5193-9303-37f585ee7935
-- title:
--   QED-M032: the $D=1$ case of the offline pruned-recursion algorithm
-- statement:
--   **The $D=1$ case of the pruned-recursion algorithm.**
--
--   Let $\varepsilon,c,y,\gamma$ satisfy the hypotheses of `thin_prod_offline_construction`:
--   $\varepsilon>0$, $c>1$, $0<y<1$, $0<\gamma$, $f(y)<0$, $b_c(y)<0$,
--   $\gamma<-\max\{f(y),b_c(y)\}/(2\ln 2)$ and $A(c)+\gamma\ln 2<(\ln 2)/\varepsilon$.
--   Then for every entry-size exponent $K$ there are a deterministic word-RAM program $A$ and a
--   constant $C>0$ such that, on every thin-product instance with $1\le D\le N^\varepsilon$, entries of
--   absolute value at most $N^K$, at most $N^2/\sqrt D$ requested pairs and $D=1$, and for every
--   admissible word size, $A$ halts within
--   $$
--   \left\lfloor C\cdot \mathrm{offlineCost}(c,y,N,1,|W|)+C\right\rfloor
--   $$
--   steps and outputs the requested entries of $XY$ in the prescribed order.
--
--   For $D=1$ each requested entry is the single product $X_{i,0}Y_{0,j}$, and there are at most
--   $N^2$ requested pairs.  The program is the fixed linear routine that computes each of these
--   products into scratch memory and copies the answers down to the output region.  The conjunct
--   `WFProg A.prog` is a harmless normalization of the program: every jump target is an address inside
--   the program and the last instruction is `halt`.  It lets the program be relocated and linked with
--   the recursion program in the dispatcher of `thin_prod_offline_algorithm`.
--
--   This child is strictly weaker than `thin_prod_offline_algorithm`: it restricts the instance class
--   to $D=1$.  The lower bound $\mathrm{offlineCost}(c,y,N,1,|W|)\ge 216\,e^{-2g}N^2$, where
--   $g=-\max\{f(y),b_c(y)\}>0$, absorbs the $34|W|+33$ steps of the routine into a constant multiple
--   of the target budget.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, proof of Theorem 5.1, pp. 14-16; building on Majdoddin, arXiv:2610.17420, Sections 3-6 and Lemma 6.1, and Alman-Vassilevska Williams, arXiv:2610.06783, Section 2.4.2 and Lemma 10.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_2d.hex_ce.Def_QED_M032_Linker

namespace OpenProblems.QEDM032
theorem thin_prod_offline_algorithm_d1 (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∀ K : ℕ, ∃ A : WRAlgo, ∃ C : ℝ, 0 < C ∧ WFProg A.prog ∧
      ∀ (x : ThinInst ε K), x.D = 1 → ∀ (w : ℕ),
        WROK A.wc (x.enc) w →
        ∃ out : List ℕ,
          RunsWithin A.prog w (x.enc) (wrBudget C (offlineCost c y x.N x.D x.pairs.length)) out ∧
          (ThinProd ε K).Correct x out := by sorry
