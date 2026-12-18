-- Prove2me | Theorems.hex_11.hex_9c.Thm_QNonlinSingle_lemma_S8
-- name    : QNonlinSingle.lemma_S8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:15.808505+00:00
-- url     : https://prove2.me/theorems/119c562a-c5d3-5b7e-a082-07bd8d52dbab
-- title:
--   Lemma S8 — Γ̂^U_k(O) is unbiased for ξ^O_k under a unitary (k+1)-design
-- statement:
--   Let $d=2^n$, $\rho$ a state, $O$ an observable (Hermitian), $1\le k\le N_M$ and $\mathcal E_{k+1}$ a unitary $(k+1)$-design. Then $\mathbb E[\hat\Gamma^U_k(O)]=\xi^O_k$.
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
--   - encoding: ℰ forms a unitary k+1-design: Φ_ℰ = Φ_H for the k+1-fold twirl (S7) → IsHaarProb μH ∧ IsExactDesign μH ν (k+1) (published: equal moment operators E[U^{⊗k+1} ⊗ Ū^{⊗k+1}]); for the protocol law also [IsProbabilityMeasure ν]; reason: the moment operator determines the twirl channel and conversely; the instance only lets Lean form the product law of the N_U draws and repeats the probability clause of IsExactDesign
--   - encoding: E and Var over U ∼ ℰ and the N_M Born-rule outcomes b_U → expect / var (Bochner integral of the bounded estimator) under cbneSetting ν ρ N_M, the joint law of (U, b_U); reason: the paper's E_U E_{b_U} is this joint expectation (Lemma S1 proof)
--   - encoding: Lemma stated for the order k of the estimator (Algorithm 1 uses k = 1, …, t) → 1 ≤ k; reason: k = 0 has no collision estimator
--   - encoding: the estimator sums over i₁ < ⋯ < i_k ≤ N_M (implicitly N_M ≥ k) → hypothesis k ≤ N_M; reason: for N_M < k the normalization binom(N_M,k) vanishes and the estimator is undefined; Lean's x/0 = 0 would make the identity false
-- source:
--   arXiv:2605.09958v2, Lemma S8, SM p. 11 (PDF 21)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Lemma S8, SM p. 11 (PDF 21): under a unitary `(k+1)`-design,
`E[Γ̂^U_k(O)] = ξ^O_k` for every observable `O`. -/
theorem lemma_S8 (n k NM : ℕ) (hk : 1 ≤ k) (hkNM : k ≤ NM) (ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hρ : IsDensity ρ) (hO : O.IsHermitian) (μH ν : Measure (U (2 ^ n)))
    (hH : IsHaarProb μH) (hν : IsExactDesign μH ν (k + 1)) :
    expect (cbneSetting ν ρ NM) (fun x => Gammahat O k x.1 x.2) = xi ρ O k := by sorry

end QNonlinSingle
