-- Prove2me | Theorems.hex_08.hex_0c.Thm_RecGaussColoring_Main_DN_blum_good_triple
-- name    : RecGaussColoring.Main.DN.blum_good_triple
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:02:48.566839+00:00
-- url     : https://prove2.me/theorems/080cfde5-1371-5f45-950d-cacdc53332af
-- title:
--   Blum's good triple: a large mostly-red second neighbourhood
-- statement:
--   Throughout, $\mathrm{alg}_P$ and its subroutines are the algorithm of the definition file `Def_RecGaussColoring_Main_DN_Alg` (KTY24, Algorithms 1–4, with Blum's subroutines and integer thresholds); $kk=\lfloor n^{a_{\mathrm{out}}/Q}\rfloor$ is the progress target and $\Psi=\lfloor n^{a_\Psi/Q}\rfloor$ Blum's parameter.
--
--   Fix $m\ge20$. There is $c>0$ such that for every $P$ with bin ratio $1+1/m$ and every 3-colourable graph $G$ on $n$ vertices with minimum degree $\Delta\ge1$, some triple $(v,i,j)$ with $S=N(v)\cap I_j$ (global degrees in bin $j$) and $T=N_i(S)$ ($S$-degrees in bin $i$) satisfies
--   $$|S|\ge\frac{c\,\Delta}{\log^2(n+2)},\qquad |E(S,T)|\ge\frac{c\,|S|\,\Delta}{\log^2(n+2)},$$
--   and $T$ contains an independent set $R$ with $|R|\ge\tfrac12\big(1-\tfrac5m\big)|T|$.
--
--   Here $R$ is the colour class with the largest degree sum, intersected with $T$. This is the existence statement underlying the two-level structure of Blum, KT12 and KTY24.
-- source:
--   A. Blum, New approximation algorithms for graph coloring, J. ACM 41(3) (1994), author version cs.cmu.edu/~avrim/Papers/coloring_worstcase.pdf, Lemma 10, Theorem 7 (with hypothesis (2) for the minimum degree), Theorem 8 and Corollary 9 (pp. 12–15)

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN

open RecGaussColoring.Main

theorem blum_good_triple (m : ℕ) (hm : 20 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : Prm) (I : Graph3), P.binM = m → ThreeColorable I → 0 < minDeg I →
      ∃ x ∈ tripleList I P,
        c * (minDeg I : ℝ) / Real.log ((I.n : ℝ) + 2) ^ 2 ≤ ((tripleSets I P x.1 x.2.1 x.2.2).1.card : ℝ) ∧
        c * ((tripleSets I P x.1 x.2.1 x.2.2).1.card : ℝ) * (minDeg I : ℝ) / Real.log ((I.n : ℝ) + 2) ^ 2 ≤
          (edgeCount I (tripleSets I P x.1 x.2.1 x.2.2).1 (tripleSets I P x.1 x.2.1 x.2.2).2 : ℝ) ∧
        ∃ R ⊆ (tripleSets I P x.1 x.2.1 x.2.2).2, Independent I R ∧
          (1 / 2 : ℝ) * (1 - 5 / (m : ℝ)) * ((tripleSets I P x.1 x.2.1 x.2.2).2.card : ℝ) ≤ (R.card : ℝ) := by sorry

end RecGaussColoring.Main.DN
