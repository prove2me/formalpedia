-- Prove2me | Theorems.hex_05.hex_90.Thm_TFIMPhaseDiagram_Classical_theorem_11_program
-- name    : TFIMPhaseDiagram.Classical.theorem_11_program
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:12:53.128058+00:00
-- url     : https://prove2.me/theorems/05900a5c-0f6a-42bc-b353-d7fedace7143
-- title:
--   Theorem 11 classical program, given Glauber mixing
-- statement:
--   This is the classical estimation program of Theorem 11 (p.10), with the mixing-time bound of Theorem 12, part 1 (p.8) supplied as a hypothesis, so that the algorithmic part is separated from the entropy-contraction analysis.
--
--   Let $J\in\mathbb R^{n\times n}$ be symmetric, $h,\eta\in\mathbb R^n$, and suppose $\Delta(J)\,\alpha(\min_i|\eta_i|)\le 1$, where $\Delta(J)$ is the spectral width and $\alpha(t)=\tanh t/t$. Assume the **mixing hypothesis**: for every mesh $M\ge3$, every family of valid cycle parameters $(K_i,w_i)_{i\le n}$ bounded by some $\eta_0\ge0$, every $\lambda\in[0,1]$ with $\lambda\Delta(J)\alpha_M(\eta_0)<1$, every $\epsilon'\in(0,1)$ and every integer
--
--   $$t\ \ge\ 2Cn\log\frac{L}{\epsilon'},\qquad C=\frac{1}{1-\lambda\Delta(J)\alpha_M(\eta_0)},\quad L=n\lceil\|J\|_\infty\rceil+1,$$
--
--   block Glauber dynamics for $\mu_\lambda=T_{\lambda W}\pi$ started from the base product law $\pi$ is $\epsilon'$-close to $\mu_\lambda$ in total variation after $t$ steps.
--
--   Then there are one admissible real-RAM program $P$ and constants $C,d$ such that for every $\epsilon,\delta\in(0,1)$ and every query $q$ (partition function, $X_S$ expectation, or Pauli string expectation) there is a Trotter mesh $M\ge3$ obeying the mesh bounds of Propositions 9 and 10 (with accuracies $\epsilon/4$ and $\epsilon/2$) for which: $P$ halts on the encoded input within the budget
--
--   $$C\,\big\lceil(1+n+\max|J_{ij}|+\max|h_i|+\max|\eta_i|+\epsilon^{-1})^d\big\rceil\,(1+\lceil\log(1/\delta)\rceil),$$
--
--   its output is measurable in the random tape, and with probability at least $1-\delta$ it is an $\epsilon/2$-accurate approximation (multiplicative for the first two query types, additive for Pauli strings) of the Trotterized target $\mathrm{Tr}(Q_M)$, $\mathrm{Tr}(X_SQ_M)/\mathrm{Tr}(Q_M)$ or $\mathrm{Tr}(OQ_M)/\mathrm{Tr}(Q_M)$.
--
--   Together with Theorem 12 (part 1), this gives the classical half of Theorem 11.
--
--   **Formalization Note** The mixing hypothesis is verbatim the conclusion of `theorem_12_tv`, quantified over all cycle systems with the given coupling matrix $J$.
-- source:
--   A computational phase diagram for the transverse field Ising model, proof of Theorem 11 (p.10, eqs. (10)-(12)) and Theorem 12 part 1 (p.8)

import Definitions.hex_fc.hex_0a.Def_TFIMPhaseDiagram_Classical_traceSetup
import Definitions.hex_2c.hex_d1.Def_TFIMPhaseDiagram_Classical_trotterTarget
import Definitions.hex_5b.hex_51.Def_TFIMPhaseDiagram_Classical_sampling

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

namespace TFIMPhaseDiagram.Classical
/-- Theorem 11 proof, p.10, with the mixing bound of Theorem 12 part 1 (p.8) taken as a hypothesis. -/
theorem theorem_11_program :
  ∃ (P : RAMProgram) (C d : ℕ), Admissible P ∧ 0 < C ∧
    ∀ (n : ℕ), 0 < n → ∀ (J : Matrix (Fin n) (Fin n) ℝ), J.IsSymm →
    ∀ (h η : Fin n → ℝ), spectralWidth J * alpha (minField η) ≤ 1 →
    (∀ (M : ℕ), 3 ≤ M →
      ∀ (K : Fin n → CycleParameters M) (w : Fin n → Fin M → Field),
      (∀ i, ValidCycle (K i) (w i)) →
      ∀ η0 : ℝ, 0 ≤ η0 → (∀ i, BoundedCycle η0 (K i)) →
      ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
        lam * spectralWidth J * alphaMesh M η0 < 1 →
        ∀ ε' : ℝ, 0 < ε' → ε' < 1 →
          ∀ t : ℕ, (t : ℝ) ≥ 2 * (1 / (1 - lam * spectralWidth J * alphaMesh M η0)) * n *
              Real.log ((annealingLength J : ℝ) / ε') →
            tv (systemRun K w J lam (systemBase K w) t) (systemTilt K w J lam) ≤ ε') →
    ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 →
    ∀ q : Query n,
      ∃ M : ℕ, 3 ≤ M ∧
        (M : ℝ) ≥ trotterConstant J h * ((trotterConstant J h + 1) * n + 2 * ∑ i, |η i|) / (ε / 4) ∧
        (M : ℝ) ≥ 15 * max ((n : ℝ) * (rowNorm J + maxField h + maxField η) / (ε / 2))
          (Real.sqrt (((n : ℝ) * (rowNorm J + maxField h + maxField η)) ^ 3 / (ε / 2))) ∧
        let input := encodeInput J h η ε δ q
        let budget := goalBudget C d J h η ε δ
        let output := ramOutput P input budget
        HaltsWithin P input budget ∧ Measurable output ∧
          1 - δ ≤ MatMulTimeLP.tapeLaw.real {ω | GoodOutput (ε / 2) q (output ω) (trotterTarget J h η M q)} := by sorry
end TFIMPhaseDiagram.Classical
