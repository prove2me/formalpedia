-- Prove2me | Theorems.hex_3c.hex_3d.Thm_Chemotaxis_Paper1_positiveStationary_leftTranslationCluster
-- name    : Chemotaxis.Paper1.positiveStationary_leftTranslationCluster
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:14:04.033686+00:00
-- url     : https://prove2.me/theorems/3c3d5274-e19e-5679-8470-ca07080ee6d2
-- title:
--   Conditional compactness of left translates of a stationary wave profile
-- statement:
--   Let $m,\alpha,\gamma\ge1$ be real exponents for the chemotactic flux, logistic reaction, and elliptic source, respectively, and let $\chi,c\in\mathbb R$ be the chemotactic sensitivity and wave speed. For a nonnegative bounded profile $f$ on $\mathbb R$, write $V_f(x)=\tfrac12\int_{\mathbb R}e^{-|x-y|}f(y)^\gamma\,dy$ for its elliptic response, where $x$ is the spatial coordinate and $y$ is the integration variable. Take real parameters $M>0$, $\kappa>0$, $\widetilde\kappa-\kappa>0$, $D>0$, $\lambda>0$, and $\Lambda\ge0$. Here $M$ is the height parameter of the prescribed upper wave barrier $b_{\kappa,M}$, $\kappa$ and $\widetilde\kappa$ are decay rates, and $D$ is the coefficient of the faster exponential. Set $g(x)=e^{-\kappa x}-De^{-\widetilde\kappa x}$ and $x_+=\log(\widetilde\kappa D/\kappa)/(\widetilde\kappa-\kappa)$. Define the lower barrier to equal $g(x_+)$ for $x\le x_+$ and $g(x)$ for $x>x_+$.
--
--   The result is conditional on a bounded, continuously differentiable profile $U\colon\mathbb R\to\mathbb R$ lying above this lower barrier and satisfying $0\le U(x)\le b_{\kappa,M}(x)$ for every $x\in\mathbb R$. Assume $|U(x)-U(y)|\le\max\{1,\Lambda\}|x-y|$ for every $x,y\in\mathbb R$. Assume also the Green representation for the step with $U$ in all three profile positions. In this representation $\lambda$ is the positive resolvent parameter, $G$ is the whole-line Green kernel, $r_-<0<r_+$ are its characteristic roots, and $\Delta$ is their gap. The step source $R\colon\mathbb R\to\mathbb R$ must be continuous and must give $U=G*R$, with $(G*R)(x)=\int_{\mathbb R}G(x-y)R(y)\,dy$. There must be a real bound $B$ with $|R(y)|\le B$ for all $y$ and $\Lambda=2B/\Delta$. For every $x\in\mathbb R$, require $e^{-r_+y}R(y)$ to be integrable on $(x,\infty)$, $e^{-r_-y}R(y)$ to be integrable on $(-\infty,x]$, and $t\mapsto G(-t)R(x+t)$ to be integrable on $\mathbb R$, where $t$ is the translated integration variable. Finally assume $U''+cU'-\chi(U^mV_U')'+U(1-U^\alpha)=0$ at every point of $\mathbb R$, with primes denoting spatial derivatives.
--
--   For every sequence $(a_n)_{n\in\mathbb N}$ of real shifts with $a_n<-n$ for each $n$, there exist a strictly increasing map $j$ from the natural numbers to the natural numbers and a profile $W\colon\mathbb R\to\mathbb R$ with the following properties.
--
--   1. The translates $x\mapsto U(x+a_{j(n)})$ converge locally uniformly to $W$. For each $L>0$ and each $\varepsilon>0$, the difference in absolute value is less than $\varepsilon$ at every $x\in[-L,L]$ for all sufficiently large $n$.
--   2. The profile $W$ is continuous and bounded and satisfies $0\le W(x)\le M$ and $g(x_+)\le W(x)$ for every $x\in\mathbb R$.
--   3. The profile $W$ is twice continuously differentiable and satisfies
--   $$
--   W''(x)+cW'(x)-\chi(W^mV_W')'(x)+W(x)(1-W(x)^\alpha)=0\qquad\text{for every }x\in\mathbb R.
--   $$
--
--   This result extracts a stationary whole-line cluster profile along a subsequence of any admissible sequence of left shifts and retains the plateau value as a global lower bound.
-- source:
--   Chemotaxis/Paper1/WavePositiveLeftEndpoint.lean, lines 89-446, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_a3.hex_7c.Def_Chemotaxis_Paper1_WavePositiveSelfStepSchauder
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Set Topology Real
open Chemotaxis

theorem Chemotaxis.Paper1.positiveStationary_leftTranslationCluster
    (p : CMParams) {c lam κ M κtilde D Λ : ℝ} {U : ℝ → ℝ}
    (hM : 0 < M) (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D)
    (hU : InLowerPinnedC1UniformModulusWaveTrap κ M
      (max 1 Λ) (lowerBarrierPlateau κ κtilde D) U)
    (A : PaperStepAnalytic p c lam M κ Λ U U U)
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0)
    {a : ℕ → ℝ} (ha : ∀ n, a n < -(n : ℝ)) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∃ W,
      LocallyUniformConverges (fun n x => U (x + a (sub n))) W ∧
      IsCUnifBdd W ∧ (∀ x, 0 ≤ W x) ∧ (∀ x, W x ≤ M) ∧
      (∀ x, lowerBarrierRaw κ κtilde D
        (lowerBarrierXPlus κ κtilde D) ≤ W x) ∧
      ContDiff ℝ 2 W ∧
      (∀ x, frozenWaveOperator p c W W x = 0) := by sorry
