-- Prove2me | Theorems.hex_37.hex_da.Thm_QNonlinSingle_theorem_2
-- name    : QNonlinSingle.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:25.29941+00:00
-- url     : https://prove2.me/theorems/37da007a-c057-5032-b0ee-c0518c242386
-- title:
--   Theorem 2 — single-basis moment estimation needs N > 12^{−1/t} d^{1−1/t} copies
-- statement:
--   For every integer $t\ge2$ and $0<\epsilon<(2t)^{1-t}$ there is $d_{t,\epsilon}\ge t$ such that for every dimension $d\ge d_{t,\epsilon}$ and every $N$: if a protocol measures $N$ copies of $\rho$ in a single orthonormal basis drawn from a law $\nu$ chosen independently of $\rho$ (deterministic or random) and outputs an estimate $\hat p_t$ of $p_t=\operatorname{tr}(\rho^t)$ by arbitrary randomized post-processing of the basis and the outcomes, with $\Pr\{|\hat p_t-\operatorname{tr}(\rho^t)|\le\epsilon\}\ge2/3$ for every $d$-dimensional state $\rho$, then $N>12^{-1/t}d^{1-1/t}$; in particular $N=\Omega(d^{1-1/t})$.
--
--   Differences from the source:
--
--   - reading: N = Ω(d^{1−1/t}) → the explicit form of Theorem S5 (its restatement): ∃ d_{t,ϵ} ≥ t ∀ d ≥ d_{t,ϵ}: N > 12^{−1/t}d^{1−1/t}; reason: Theorem S5 (PDF 49) is labelled 'Restatement of Theorem 3', a typo for Theorem 2 (the S10 introduction refers to 'Theorem 3 of the main text' for this lower bound)
--   - generalization: n-qubit states, d = 2^n → every integer dimension d ≥ d_{t,ϵ}; reason: Sec. S10 states the bound for an arbitrary d-dimensional state; it specializes to d = 2^n
--   - encoding: basis chosen at random independently of ρ; estimator with access to basis and outcomes, using extra randomness → a probability law ν on unitaries (basis = columns) and a kernel est(V, y) of probability laws on ℝ; success probability ∫⁻ Σ_y Pr(y|ρ,V) est(V,y){|x − p_t| ≤ ϵ} dν; reason: the protocol class of Sec. S10 A
-- source:
--   arXiv:2605.09958v2, Theorem 2, p. 3; formal version Theorem S5, SM p. 39 (PDF 49)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_d0.hex_ea.Def_QNonlinSingle_LowerBound
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Theorem 2, p. 3, in its explicit form Theorem S5, SM p. 39 (PDF 49): for
every integer `t ≥ 2` and `0 < ϵ < (2t)^{1−t}` there is `d_{t,ϵ} ≥ t` such that for every
dimension `d ≥ d_{t,ϵ}` and every `N`, a protocol that measures `N` copies of `ρ` in one
orthonormal basis (drawn from a law `ν` independent of `ρ`) and outputs a (possibly randomized)
estimate `p̂_t` of `tr(ρ^t)` from the basis and the outcomes, with
`Pr{|p̂_t − tr(ρ^t)| ≤ ϵ} ≥ 2/3` for every `d`-dimensional state `ρ`, must have
`N > 12^{−1/t} d^{1−1/t}` (so `N = Ω(d^{1−1/t})`). -/
theorem theorem_2 (t : ℕ) (ht : 2 ≤ t) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε < (2 * (t : ℝ)) ^ (1 - (t : ℤ))) :
    ∃ d₀ : ℕ, t ≤ d₀ ∧ ∀ (d : ℕ), d₀ ≤ d → ∀ (N : ℕ) (ν : Measure (U d))
      (est : U d → (Fin N → Fin d) → Measure ℝ),
      IsProbabilityMeasure ν → (∀ V y, IsProbabilityMeasure (est V y)) →
      (∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensity ρ → 2 / 3 ≤ singleBasisSuccess ν est ρ t ε) →
      (12 : ℝ) ^ (-(1 / (t : ℝ))) * (d : ℝ) ^ (1 - 1 / (t : ℝ)) < N := by sorry

end QNonlinSingle
