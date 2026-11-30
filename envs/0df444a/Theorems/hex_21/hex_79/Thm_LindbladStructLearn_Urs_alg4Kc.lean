-- Prove2me | Theorems.hex_21.hex_79.Thm_LindbladStructLearn_Urs_alg4Kc
-- name    : LindbladStructLearn.Urs.alg4Kc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:01:01.902865+00:00
-- url     : https://prove2.me/theorems/217991fe-c9a5-4498-8067-4b8fb7a4ee0b
-- title:
--   Deterministic accuracy of Algorithm 4 with the rooted-Ursell error map
-- statement:
--   Let $k\ge1$, $0<\varepsilon<g$, $d\ge1$, and let $\lambda$ be the parameters of a $k$-local Lindbladian with $\|\lambda\|_{B1}\le g$ that is $\varepsilon/(100\cdot16^k)$-close to degree $d$. Put $t=c_0/g$ and $T=\lceil\log_2(g/\varepsilon)\rceil$, and let $0\le\theta\le\varepsilon/(C_1gd)$. Let $\ell$ be Phase I data with $\|\ell-\exp_t(\lambda)\|\le\theta$, and let $\mathrm{ex}_0,\mathrm{ex}_1,\dots$ be measured data such that, in every round $j<T$ in which the iterate $x^{(j)}$ has $\|\mathrm{ext}(x^{(j)})\|_{B1}\le2g$, $\|\mathrm{ex}_j-\exp_t(x^{(j)})\|\le\theta$. Then the output of the refinement loop $x^{(j+1)}=\mathrm{round}\big(x^{(j)}-A^{-1}\mathrm{round}\,\widehat F_K(t,\mathrm{ex}_j,\ell)\big)$ satisfies
--   $$\|\mathrm{ext}(x^{(T)})-\lambda\|_{B1}\le\varepsilon\quad\text{and}\quad|\mathrm{ext}(x^{(T)})_Q-\lambda_Q|\le\varepsilon\ \text{ for all }Q.$$
--
--   This is the deterministic core of Algorithm 4, in the corrected form that uses the rooted Ursell transform for the error map; the measured data enter only through their accuracy $\theta$.
--
--   **Formalization Note** This lemma is one step of the machine-level proof of Theorem 1.1 for the program `prog11 k`, which implements Algorithm 4 with the rooted-Ursell error map `FKhat`. The machine model (`MState`, `Exec2`, `Runs`, `DetRun`, `Reach`, `mass`, `wexp`), the program and its memory layout (record addresses `recA`, scratch cells `scC`, mask buffer `mbC`, backup cells `bkC`) and the specification functions are defined in `Definitions.Def_LindbladStructLearn_Learner11` and the definition files it imports. Throughout, a record index $j<K=K_c(k,n)$ enumerates digit vectors $D_j$ (`Dseq`) that encode Pauli pairs $Q_j=$ `pairOf` $D_j$ of support size at most $k$; `isIdxD` singles out the records that encode an index pair ($Q_{j,1}\neq I$).
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Theorem 1.1 and Algorithm 4 (Section 5), implemented on the mission's log-cost RAM model; corrected via the rooted Ursell transform (see the mission discussion)

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
theorem alg4Kc (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (g ε : ℝ) (hg : 0 < g) (hε : 0 < ε) (hεg : ε < g)
    (lam : Pauli n × Pauli n → ℂ) (hlam : IsLindbladParams lam) (hloc : IsKLocal k lam) (hB1 : b1Norm lam ≤ g)
    (d : ℕ) (hd : 1 ≤ d) (hdeg : ApproxDegLe (ε / (100 * 16 ^ k)) lam d)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ ε / (C1K k * g * d))
    (el : Idx n k → ℂ) (ex : ℕ → Idx n k → ℂ)
    (hel : ‖el - expVec (c0K k / g) (toIdx lam)‖ ≤ θ)
    (hex : ∀ j < ⌈Real.logb 2 (g / ε)⌉₊,
        b1Norm (ext (alg4Iter n k d g (fun j _ => FKhat n k (c0K k / g) (ex j) el) j)) ≤ 2 * g →
        ‖ex j - expVec (c0K k / g) (alg4Iter n k d g (fun j _ => FKhat n k (c0K k / g) (ex j) el) j)‖ ≤ θ) :
    b1Norm (ext (alg4Iter n k d g (fun j _ => FKhat n k (c0K k / g) (ex j) el)
          ⌈Real.logb 2 (g / ε)⌉₊) - lam) ≤ ε ∧
      ∀ Q, ‖ext (alg4Iter n k d g (fun j _ => FKhat n k (c0K k / g) (ex j) el)
          ⌈Real.logb 2 (g / ε)⌉₊) Q - lam Q‖ ≤ ε := by sorry
end LindbladStructLearn.Urs
