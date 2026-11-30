-- Prove2me | Theorems.hex_42.hex_7b.Thm_LindbladStructLearn_Mach_M11_rounds_prob11
-- name    : LindbladStructLearn.Mach.M11.rounds_prob11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:55:36.899122+00:00
-- url     : https://prove2.me/theorems/427b97f3-a6e3-4e86-a9b7-95dc703a73f5
-- title:
--   Success probability of the remaining rounds
-- statement:
--   Let $0<\varepsilon<g$, $0<\delta<1$, $d\ge1$, and let $\lambda$ be the parameters of a $k$-local Lindbladian with $\|\lambda\|_{B1}\le g$ that is $\varepsilon/(100\cdot16^k)$-close to degree $d$. Let $t=c_0/g$, $\eta=\eta_{11}$, $T=T_{11}(g,\varepsilon)$, and let $\ell$ satisfy the Phase I accuracy $\|\ell-\exp_t(\lambda)\|\le t\eta$. For every $r\ge1$ and $j$ with $j+r=T$, every sequence $\mathrm{ex}$ of measured data that was accurate in all previous rounds (whenever the iterate had $B1$-norm at most $2g$), and every state $V$ satisfying the loop invariant at round $j$ with the iterate $x^{(j)}$ of Algorithm 4,
--   $$1-r\,K\cdot4\exp\!\Big(-\frac{(3t\eta/8)^2\,m}{48}\Big)\ \le\ \mathbb E_V\big[\mathbf 1\{\text{halted with }\|\widehat\lambda-\lambda\|_{B1}\le\varepsilon\text{ and }\max_Q|\widehat\lambda_Q-\lambda_Q|\le\varepsilon\}\big],$$
--   where the expectation is over the remaining $r$ rounds run with work budget $r\,(C_r+\mathrm{updCost11}+3)$ and $m$ is the number of shots per round.
--
--   The proof is an induction on $r$: a round fails only if one of the $K$ estimated coefficients misses by more than $3t\eta/8$ (Hoeffding), and if no round fails the final estimate is accurate by the deterministic analysis of Algorithm 4 (`alg4Kc`).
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

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
open Classical in
theorem rounds_prob11 {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (g ε δ : ℝ) (hg : 0 < g) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hεg : ε < g) (lam : Pauli n × Pauli n → ℂ) (hlam : IsLindbladParams lam)
    (hloc : IsKLocal k lam) (hB1 : b1Norm lam ≤ g) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : ApproxDegLe (ε / (100 * 16 ^ k)) lam d)
    (h : 0 < (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ).teta) (Cr : ℕ)
    (hN : ∀ v0, maxbp v0 n ≤ nbits (Kc k n) →
      roundCost n k (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ) h v0 ≤ Cr)
    (el : Idx n k → ℂ)
    (hel : ‖el - expVec (c0K11 k / g) (toIdx lam)‖ ≤ c0K11 k / g * eta11 k g ε d)
    (D0 : List ℝ) (evo : ℝ → Super (Qubits n) (Qubits n)) :
    ∀ r j, j + r = T11 g ε → 1 ≤ r → ∀ ex : ℕ → Idx n k → ℂ,
      (∀ i < j, b1Norm (ext (it11 n k d g (c0K11 k / g) el ex i)) ≤ 2 * g →
        ‖ex i - expVec (c0K11 k / g) (it11 n k d g (c0K11 k / g) el ex i)‖ ≤ c0K11 k / g * eta11 k g ε d) →
      ∀ V, DInv11 hn (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ) g d el D0 j
          (it11 n k d g (c0K11 k / g) el ex j) V →
      ENNReal.ofReal (1 - r * (Kc k n * (4 * Real.exp (-((3 * (c0K11 k / g * eta11 k g ε d) / 8) ^ 2 *
          (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ).m / 48))))) ≤
        wexp (prog11 k) n evo (r * Br11 k n Cr) V (ffin11 n k lam ε) := by sorry
end LindbladStructLearn.Mach.M11
