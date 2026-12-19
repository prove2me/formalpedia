-- Prove2me | Theorems.hex_18.hex_13.Thm_WSSRobust_proposition_37
-- name    : WSSRobust.proposition_37
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:36.877008+00:00
-- url     : https://prove2.me/theorems/1813d3b0-7885-5bc8-b60b-09d493070f41
-- title:
--   Proposition 37 (marginal constraints admit exact failure at $\varepsilon=0$): the eigenbasis mixture $\tau\in M_0$ forces $\lambda=(n)$ and the lower bound $\tfrac12p_1(1-p_1)$
-- statement:
--   Let $\rho=\sum_kp_k|v_k\rangle\langle v_k|$ be mixed ($p_1<1$), where $p=\operatorname{spec}\rho$ is non-increasing and $(v_k)$ is an orthonormal eigenbasis. Let $\tau=\sum_{k=1}^dp_k(|v_k\rangle\langle v_k|)^{\otimes n}$ (eq. (44)) and $n\ge1$. Then:
--
--   (i) $\tau\in M_0$: $\tau$ is a state and every single-copy marginal of $\tau$ equals $\rho$.
--
--   (ii) Weak Schur sampling on $\tau$ outputs $\lambda=(n,0,\dots,0)$ with probability one: $P(\lambda;\tau)=1$ for $\lambda=(n)$ and $0$ otherwise. For this outcome $\hat p=(1,0,\dots,0)$ and $\tfrac12\|\hat p-p\|_1=1-p_1$, so the expected error is $1-p_1$.
--
--   (iii) Consider the two targets $\rho$ and $|v_1\rangle\langle v_1|$, each with adversarial inputs from its own class $M_0$. For every measurement and estimator, the larger of the two worst-case expected errors is at least $\tfrac12p_1(1-p_1)$.
--
--   Differences from the source:
--   - encoding: indices k ∈ [d], rows 1..d, p_1, p_d → Fin d (0-based): Lean index k is the paper's k+1, index 0 is p_1; reason: relabeling
--   - encoding: every measurement on n copies and every estimator → every Protocol: an OperatorPOVM on a measurable outcome space in Type and a measurable estimator into ℝ^d; expectations as [0,∞]-valued lower integrals; reason: no finiteness of the outcome space is assumed; lower integrals need no integrability hypothesis and agree with the paper's expectations
--   - encoding: d implicit (mixed ρ forces d ≥ 2) → [NeZero d] instance; reason: only makes the index 0 (p_1, v_1) available; every mixed state has d ≥ 2
--   - encoding: 'every n ≥ 1' (ii) and 'independent of n' (iii) → the statement for a fixed but arbitrary n ≥ 1; reason: universal over n as a binder
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Proposition 37, p. 18

import Mathlib
import Definitions.hex_85.hex_21.Def_WSSRobust_Estimation

noncomputable section

open scoped Matrix ENNReal Topology
open Filter MeasureTheory

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur QAlgorithms.Measurements

/-- Proposition 37 (Marginal constraints admit exact failure at ε = 0), arXiv:2610.03582v3,
p. 18, eq. (44). Let `ρ = Σ_k p_k |v_k⟩⟨v_k|` be mixed (`p_1 < 1`), with `(v_k)` an orthonormal
eigenbasis along `p = spec ρ`, and `τ = Σ_k p_k (|v_k⟩⟨v_k|)^{⊗n}`. For every `n ≥ 1`:
(i) `τ ∈ M_0`: `τ` is a state and every single-copy marginal of `τ` equals `ρ`;
(ii) weak Schur sampling on `τ` outputs `λ = (n, 0, …, 0)` with probability one, so
`p̂ = (1, 0, …, 0)` and `½‖p̂ − p‖₁ = 1 − p_1` deterministically (its expectation is `1 − p_1`);
(iii) for every measurement and estimator, the larger of the worst-case expected errors for the
targets `ρ` and `|v_1⟩⟨v_1|`, each against the inputs in that target's class `M_0`, is at least
`½ p_1 (1 − p_1)`. (Lean's index `0` is the paper's index `1`.) -/
theorem proposition_37 {d : ℕ} [NeZero d] (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : IsDensityMatrix ρ) (hmixed : spec ρ 0 < 1) (v : Fin d → EuclideanSpace ℂ (Fin d))
    (hv : IsSortedEigenbasis ρ v) (n : ℕ) (hn : 1 ≤ n) :
    (eigenMixture n (spec ρ) v ∈ marginalClass n ρ 0 ∧
      ∀ i : Fin n, marginal i (eigenMixture n (spec ρ) v) = ρ) ∧
    ((∀ lam : Partition d n, outcomeProb (eigenMixture n (spec ρ) v) lam =
        if lam.val.rowLen 0 = n then 1 else 0) ∧
      (∀ lam : Partition d n, lam.val.rowLen 0 = n →
        estimate lam = Pi.single 0 1 ∧ loss (spec ρ) lam = 1 - spec ρ 0) ∧
      expMeas (eigenMixture n (spec ρ) v) (loss (spec ρ)) = 1 - spec ρ 0) ∧
    (∀ P : Protocol d n,
      ENNReal.ofReal (spec ρ 0 * (1 - spec ρ 0) / 2) ≤
        max (worstRisk P ρ (marginalClass n ρ 0))
          (worstRisk P (pureDensity (v 0)) (marginalClass n (pureDensity (v 0)) 0))) := by sorry

end WSSRobust
