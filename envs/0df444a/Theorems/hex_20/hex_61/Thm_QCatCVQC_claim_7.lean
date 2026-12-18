-- Prove2me | Theorems.hex_20.hex_61.Thm_QCatCVQC_claim_7
-- name    : QCatCVQC.claim_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:42.833121+00:00
-- url     : https://prove2.me/theorems/20614317-de74-5f56-92ec-f5ad4c58f49d
-- title:
--   Claim 7 — Good transcripts have many qualifying rounds
-- statement:
--   In the unconditioned experiment, with $J$ the number of qualifying rounds (9),
--
--   $$\Pr[\tau\in\mathsf{Good}\text{ and }J<\Delta N/12]\le e^{-\Delta^2N/2048}+e^{-\Delta^2N/512}.$$
--
--   Differences from the source:
--   - generalization: the unconditioned experiment of Construction 4 with a QPT prover → every sequential test/check experiment with fair branch choices and arbitrary history-dependent conditional laws; reason: the proof uses only these features; Construction 4 with any prover induces such an experiment
--   - encoding: c, s probabilities with Δ = c − s > 0 → hypotheses 0 ≤ s and (c + s)/2 ≤ 1; reason: used in the proof (p. 54: 's + Δ/2 = (c + s)/2 ≤ 1')
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 53 (PDF 56), Claim 7

import Mathlib
import Definitions.hex_8a.hex_8b.Def_QCatCVQC_Amp_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Claim 7** (proof of Theorem 14; arXiv:2602.09282v2, p. 53, PDF 56). In the unconditioned experiment,
`Pr[τ ∈ Good and J < ΔN/12] ≤ e^{−Δ²N/2048} + e^{−Δ²N/512}`, `J` the number of qualifying rounds (9).
(Thresholds `c, s` with `0 ≤ s`, `Δ = c − s > 0`, `(c + s)/2 ≤ 1`.) -/
theorem claim_7 {E : Type} [Fintype E] [Inhabited E] (g : RepGame E) (hg : g.Valid) (N : ℕ) (c s η : ℝ) (hη : 0 < η ∧ η ≤ 1) (hΔ : 0 < c - s) (hs : 0 ≤ s)
    (hcs : s + (c - s) / 2 ≤ 1) :
    g.P N (fun h => g.Good c s η h ∧ (g.J c s η h : ℝ) < (c - s) * N / 12) ≤
      Real.exp (-((c - s) ^ 2 * N / 2048)) + Real.exp (-((c - s) ^ 2 * N / 512)) := by sorry

end QCatCVQC
