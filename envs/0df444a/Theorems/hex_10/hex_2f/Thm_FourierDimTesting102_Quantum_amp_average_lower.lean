-- Prove2me | Theorems.hex_10.hex_2f.Thm_FourierDimTesting102_Quantum_amp_average_lower
-- name    : FourierDimTesting102.Quantum.amp_average_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:37:12.506646+00:00
-- url     : https://prove2.me/theorems/102f1536-899f-5498-8c31-6a9998321301
-- title:
--   Averaged amplification with unknown success probability: success $\ge 1/8$
-- statement:
--   Let $\varepsilon>0$, let $p\in[2\varepsilon,1]$ and let $L$ be a natural number with $L\ge 2/\sqrt\varepsilon$. Put $\theta=\arcsin\sqrt p$. Then
--   $$\frac p2+\frac{1}{2(L+1)}\sum_{j=0}^{L}\sin^2\big((2j+1)\theta\big)\ \ge\ \frac18 .$$
--
--   Interpretation: a marked event has unknown probability $p\ge 2\varepsilon$. With probability $1/2$ one measures directly (success probability $p$); otherwise one applies $j$ amplitude-amplification iterates with $j$ uniform on $\{0,\dots,L\}$ (success probability $\sin^2((2j+1)\theta)$). The left-hand side is the resulting success probability, and it is bounded below by an absolute constant although $p$ is unknown and too many iterates may overshoot. This is the averaged-iterate-count step of the round schedule of Algorithm 1 (Chen 2026, p.14), in the spirit of Boyer–Brassard–Høyer–Tapp.
-- source:
--   Kenny Chen, Exponential Quantum Advantage in Testing Fourier Dimensionality, STOC 2027 submission #102, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/102.pdf, p.14, proof of Theorem 3.1 (O(1/sqrt eps) amplification step); averaging lemma of Boyer-Brassard-Hoyer-Tapp 1998, Lemma 2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace FourierDimTesting102.Quantum

/-- Averaged amplification with an unknown success probability (the round schedule of
Algorithm 1, p.14): if a marked event has probability `p` with `2ε ≤ p ≤ 1`, and the cap `L`
satisfies `L ≥ 2/√ε`, then running no iterate with probability `1/2`, and otherwise `j` iterates
for `j` uniform on `{0,…,L}`, finds a marked outcome with probability at least `1/8`. -/
theorem amp_average_lower (p ε : ℝ) (L : ℕ) (hε : 0 < ε) (hp : 2 * ε ≤ p) (hp1 : p ≤ 1)
    (hL : 2 / Real.sqrt ε ≤ L) :
    1 / 8 ≤ p / 2 + (1 / (2 * ((L : ℝ) + 1))) *
      ∑ j ∈ Finset.range (L + 1), Real.sin ((2 * (j : ℝ) + 1) * Real.arcsin (Real.sqrt p)) ^ 2 := by
  sorry

end FourierDimTesting102.Quantum
