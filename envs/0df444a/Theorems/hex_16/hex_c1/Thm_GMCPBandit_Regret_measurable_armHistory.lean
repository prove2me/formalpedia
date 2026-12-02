-- Prove2me | Theorems.hex_16.hex_c1.Thm_GMCPBandit_Regret_measurable_armHistory
-- name    : GMCPBandit.Regret.measurable_armHistory
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:36:14.204246+00:00
-- url     : https://prove2.me/theorems/16c1e048-a11e-5a77-acb6-747ab2a33aea
-- title:
--   Measurability of the G-MCP-Bandit decisions
-- statement:
--   Let $(\nu,g)$ be a GLM reward family, let $\mathrm{sel}$ be a weighted-Lasso selection rule satisfying the 2sWL requirements (in particular, measurable in the data and the weights), and let $\mathrm{tb}$ be a tie-breaking rule, measurable in the scores. For every $t\ge0$ the map
--   $$\big((x_s)_{s},(r_s)_{s},(v_s)_{s},(u_s)_{s}\big)\ \longmapsto\ (\pi_s)_{s},$$
--   sending the input sequences (covariates $x_s\in\mathbb R^d$, potential rewards $r_s\in\mathbb R^K$, coins $v_s\in\mathbb R$, draws $u_s\in\{1,\dots,K\}$) to the decisions computed by the G-MCP-Bandit up to round $t$, is measurable. The sequence spaces carry their product $\sigma$-algebras and the decisions the discrete one.
--
--   Measurability is implicit throughout the paper: the cumulative regret on p. 7 is an expectation of a function of the decisions, and the proof of Proposition 6 conditions on the history (EC.30). Together with `arm_causal`, it lets the decision indicator $\mathbf 1\{\pi_t=k\}$ be written as a measurable function of the history and the current covariate, which is what the martingale bound for the whole-sample score requires.
--
--   **Formalization Note** Each round is a finite case analysis: on the random-sample sets $\mathcal R_k(t-1)$, the whole-sample sets $\mathcal W_k(t-1)$ and the shortlist $\Pi_t$, each ranging over countably many finite sets with measurable fibres. On each case the 2sWL estimates and scores are measurable compositions.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 7 (cumulative regret as an expectation), p. 14 (algorithm box), p. 12 (2sWL procedure); p. ec4, (EC.30)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Measurability of the decisions** (implicit in the expectations of the regret, p. 7, and in the
conditional expectations of (EC.30)). For a measurable 2sWL selection rule and a measurable
tie-breaking rule, the decision history computed up to round `t` is a measurable function of the
input sequences (covariates, potential rewards, coins, draws), for the product σ-algebras. -/
theorem measurable_armHistory {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax b : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel)
    (tb : ArgmaxRule K) (htb : IsArgmaxRule tb) (θ : AlgParams) (t : ℕ) :
    Measurable (fun q : (ℕ → Fin d → ℝ) × (ℕ → Fin K → ℝ) × (ℕ → ℝ) × (ℕ → Fin K) =>
      armHistory ν g sel tb θ q.1 q.2.1 q.2.2.1 q.2.2.2 t) := by sorry

end GMCPBandit.Regret
