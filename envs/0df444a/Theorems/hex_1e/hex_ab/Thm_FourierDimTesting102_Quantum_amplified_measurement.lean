-- Prove2me | Theorems.hex_1e.hex_ab.Thm_FourierDimTesting102_Quantum_amplified_measurement
-- name    : FourierDimTesting102.Quantum.amplified_measurement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:38:00.976384+00:00
-- url     : https://prove2.me/theorems/1eab749e-06f9-52af-b839-cd9e6289e272
-- title:
--   Measurement statistics of the amplified Fourier-sampling round
-- statement:
--   Let $f:\mathbb F_2^n\to\{-1,1\}$ be a boolean function with Fourier coefficients $\widehat f(s)$, let $W\le\mathbb F_2^n$ be a linear subspace, and let $j\ge 0$. Consider Step 3 of Algorithm 1: the one-query preparation $A_f=H\,O_f\,H$ applied to $|0^n\rangle|1\rangle$ gives $|\psi_f\rangle|1\rangle$ with $|\psi_f\rangle=\sum_s\widehat f(s)|s\rangle$; it is followed by $j$ amplitude-amplification iterates $G=A_f R_0 A_f^{\dagger} R_W$, where $R_W$ negates the basis strings $s\notin W$ and $R_0=2|0^n,1\rangle\langle 0^n,1|-I$. This uses $2j+1$ oracle queries. Measure the whole register of the resulting state $G^jA_f|0^n,1\rangle$ in the computational basis. Write
--   $$\operatorname{wt}(\overline W)=\sum_{s\notin W}\widehat f(s)^2,\qquad \theta=\arcsin\sqrt{\operatorname{wt}(\overline W)}.$$
--   Then:
--
--   1. the outcome probabilities sum to $1$;
--   2. every outcome of positive probability carries a string $s$ with $\widehat f(s)\neq0$;
--   3. $\operatorname{wt}(\overline W)\le 1$;
--   4. the probability that the measured string lies outside $W$ equals
--   $$\sin^2\big((2j+1)\theta\big).$$
--
--   This is the standard two-dimensional analysis of amplitude amplification, specialised to the frozen circuit of Algorithm 1; it gives both the completeness (outcomes stay in the Fourier support) and the per-round success probability of the tester.
--
--   **Formalization Note** The circuit is the published `amplifiedAlg W j`, run with the XOR oracle `xorOracle f`; outcomes are triples (string, target bit, one-point workspace).
-- source:
--   Kenny Chen, Exponential Quantum Advantage in Testing Fourier Dimensionality, STOC 2027 submission #102, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/102.pdf, p.13 Lemma 3.1 and p.14 Algorithm 1 step 3 / proof of Theorem 3.1 (amplitude amplification, de Wolf lecture notes §7.3)

import Definitions.hex_5c.hex_14.Def_FourierDimTesting102_Quantum_Algorithm

namespace FourierDimTesting102.Quantum

open QAlgorithms

open Classical in
/-- Step 3 of Algorithm 1 (p.14), analysed: the measurement statistics of the `(2j+1)`-query
amplified preparation `amplifiedAlg W j` run against the XOR oracle of `f`. The outcome
probabilities sum to `1`; every outcome of positive probability carries a string `s` with
`f̂(s) ≠ 0`; the outside mass satisfies `wt(W̄) ≤ 1`; and the probability of measuring a string
outside `W` is `sin²((2j+1)θ)` with `θ = arcsin √wt(W̄)`. -/
theorem amplified_measurement {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) (j : ℕ) :
    (∑ z, prob ((amplifiedAlg W j).finalState (xorOracle f)) z = 1) ∧
    (∀ z, 0 < prob ((amplifiedAlg W j).finalState (xorOracle f)) z → coeff f z.1.1 ≠ 0) ∧
    wtOut f W ≤ 1 ∧
    (∑ z ∈ Finset.univ.filter (fun z : Reg n => z.1.1 ∉ W),
        prob ((amplifiedAlg W j).finalState (xorOracle f)) z) =
      Real.sin ((2 * (j : ℝ) + 1) * Real.arcsin (Real.sqrt (wtOut f W))) ^ 2 := by sorry

end FourierDimTesting102.Quantum
