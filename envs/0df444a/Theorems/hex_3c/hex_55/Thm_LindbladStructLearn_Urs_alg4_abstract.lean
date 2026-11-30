-- Prove2me | Theorems.hex_3c.hex_55.Thm_LindbladStructLearn_Urs_alg4_abstract
-- name    : LindbladStructLearn.Urs.alg4_abstract
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:37:08.097981+00:00
-- url     : https://prove2.me/theorems/3c558954-67c6-4830-bfd9-e2b08f014dd0
-- title:
--   Theorem 5.2 (iterative learning, Algorithm 4) for an abstract error map with a $B_1$ Jacobian bound
-- statement:
--   Let $k\ge1$, $0<\varepsilon<g$, and let $\lambda$ be a $k$-local Lindbladian coefficient vector with $\|\lambda\|_{B_1}\le g$ and $\deg_{\varepsilon/(100\cdot16^k)}(\lambda)\le d$, $d\ge1$. Let $F$ be any map on $k$-local coefficient vectors such that, for all $x$ with $\|x\|_{B_1}\le2g$,
--   $$\|F(x)-A_k(x-\lambda)\|_{B_1}\le c\,\|x-\lambda\|_{B_1},\qquad 1000\cdot16^k\,c\le1.$$
--   Let $T=\lceil\log_2(g/\varepsilon)\rceil$ and let $x^{(j)}$ be the iterates of Algorithm 4 (`alg4Iter`) run with estimates $\hat F_j$ such that $\|F(x^{(j)})-\hat F_j(x^{(j)})\|_\infty\le\eta$ for $j<T$, where $0<\eta<\varepsilon/(96000\cdot256^kd)$. Then
--   $$\|x^{(T)}-\lambda\|_{B_1}\le\varepsilon\qquad\text{and}\qquad|x^{(T)}_{\bar P}-\lambda_{\bar P}|\le\varepsilon\ \text{for every pair }\bar P.$$
--
--   This is the paper's Theorem 5.2 with Corollary 5.3 turned into a hypothesis on $F$, so that it can be applied to the corrected error map.
--
--   **Formalization Note** This lemma belongs to a corrected route to Theorem 1.1 (the paper's Lemma 4.1, Corollary 5.3 and Theorem 5.2 are false as stated, see the mission discussion). The vocabulary (`Lt`, `Lsum`, `Ef`, `urs`, `Kf`, `rpair`, `tsupp`, `Sep2`, `Rch`, `Anch`, the constants `uc`, `uD`, `uB`, `CG`, `uS`, `uL` and the error map `FK`) is defined in `Definitions.Def_LindbladStructLearn_Urs`; the Möbius weight `Wt` comes from `Definitions.Def_LindbladStructLearn_Learner18`.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Section 4 (Lemmas 4.1, 4.4, 4.7, eqs. (4.1)–(4.14)) and Section 5 (Theorem 5.2, Corollary 5.3, Algorithm 4); corrected via the rooted Ursell transform

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
theorem alg4_abstract (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (g ε : ℝ) (hg : 0 < g) (hε : 0 < ε)
    (hεg : ε < g) (lam : Pauli n × Pauli n → ℂ) (hlam : IsLindbladParams lam)
    (hloc : IsKLocal k lam) (hB1 : b1Norm lam ≤ g) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : ApproxDegLe (ε / (100 * 16 ^ k)) lam d)
    (F : (Idx n k → ℂ) → (Idx n k → ℂ)) (c : ℝ) (hc0 : 0 ≤ c) (hc : 1000 * 16 ^ k * c ≤ 1)
    (hF : ∀ x : Idx n k → ℂ, b1Norm (ext x) ≤ 2 * g →
      b1Norm (ext (F x - Matrix.mulVec (Amat n k) (x - toIdx lam))) ≤ c * b1Norm (ext (x - toIdx lam)))
    (η : ℝ) (hη : 0 < η) (hη' : η < ε / (96000 * 256 ^ k * d))
    (Fhat : ℕ → (Idx n k → ℂ) → (Idx n k → ℂ))
    (hFh : ∀ j < ⌈Real.logb 2 (g / ε)⌉₊,
      ‖F (alg4Iter n k d g Fhat j) - Fhat j (alg4Iter n k d g Fhat j)‖ ≤ η) :
    b1Norm (ext (alg4Iter n k d g Fhat ⌈Real.logb 2 (g / ε)⌉₊) - lam) ≤ ε ∧
      ∀ Q : Pauli n × Pauli n,
        ‖ext (alg4Iter n k d g Fhat ⌈Real.logb 2 (g / ε)⌉₊) Q - lam Q‖ ≤ ε := by sorry
end LindbladStructLearn.Urs
