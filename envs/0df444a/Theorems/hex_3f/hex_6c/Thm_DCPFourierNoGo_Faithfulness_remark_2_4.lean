-- Prove2me | Theorems.hex_3f.hex_6c.Thm_DCPFourierNoGo_Faithfulness_remark_2_4
-- name    : DCPFourierNoGo.Faithfulness.remark_2_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-14T22:17:35.439676+00:00
-- url     : https://prove2.me/theorems/3f6c3ab9-fdb7-56cc-954d-bc0569339ede
-- title:
--   Remark 2.4 — restarts and amplification do not circumvent Corollary 2.2: expected runs ≥ $2^{n/9-1}$ on some secret, or eventual advantage ≤ $(4mn^{c+1}+2)\,2^{-n/9}$
-- statement:
--   Throughout, $n\ge1$ and $N=2^n$. As in Corollary 2.2, one run of the algorithm of [Sim26] uses $m=L\cdot s$ Fourier samples, split into $L$ blocks of $s$ coordinates with $r$-bit Step-3 summaries, where $2^r\le n$ and $2^s\le n^c$ (Simon's $r=\log n$, $s=c\log n$); after Step 3 it acts only on the Step-3 state $\rho^{(3)}_d$ (labels discarded) and outputs one of $\{\mathrm{restart},0,1\}$. Fix two secrets $d_0,d_1\in\mathbb Z_N$ with opposite least-significant bits.
--
--   The full algorithm makes several runs, to retry after a `restart` and to amplify its guess. Consider any multi-run algorithm: each run acts on a fresh copy of $\rho^{(3)}_d$ with a measurement that may depend on the classical outputs of the earlier runs, and after each run a rule on these outputs decides whether to run again or to halt with a bit. Then
--
--   $$
--   \mathbb E_{d_0}[\#\text{runs}]\ge 2^{n/9-1}\quad\text{or}\quad\mathbb E_{d_1}[\#\text{runs}]\ge 2^{n/9-1}\quad\text{or}\quad \max_{S\subseteq\{0,1\}}\big|\Pr_{d_0}[\mathrm{out}\in S]-\Pr_{d_1}[\mathrm{out}\in S]\big|\le 4\,m\,n^{c+1}\,2^{-n/9}+2\cdot2^{-n/9}.
--   $$
--
--   So either the algorithm has expected runtime $\Omega(2^{n/9})$ for one of the two secrets, or its eventual distinguishing advantage is at most $\mathrm{poly}(n)\,2^{-n/9}$: it cannot both run in subexponential expected time and have inverse-subexponential advantage. (Proof in the remark: truncate at $T=2^{\lfloor 2n/9\rfloor}$ runs; a hybrid argument over the runs with Corollary 2.2's per-run bound $4mn^{c+1}2^{-n/3}$ gives $T\cdot4mn^{c+1}2^{-n/3}\le4mn^{c+1}2^{-n/9}$ for the truncated algorithm; if some secret had $\Pr[\tau>T]\ge2^{-n/9}$ its expected number of runs would be $\ge2^{-n/9}\cdot2^{\lfloor2n/9\rfloor}\ge2^{n/9-1}$, and otherwise each eventual law is within $2^{-n/9}$ of its truncated law.)
--
--   **Formalization Note** The expected number of runs is valued in $[0,\infty]$, so an algorithm that fails to halt with positive probability has $\mathbb E[\#\text{runs}]=\infty$ and satisfies the first alternatives. The bound $2^{n/9-1}$ and the right-hand side are compared in $[0,\infty]$ through `ENNReal.ofReal`.
--
--   Differences from the source:
--   - reading: poly(n)·2^{−n/9} (with poly(n) from Corollary 2.2) → 4·m·n^{c+1}·2^{−n/9} + 2·2^{−n/9}, m = L·s; reason: the remark's bound is 2^{2n/9}·ε + 2·2^{−n/9} with Corollary 2.2's ε, whose published value is 4 m n^{c+1} 2^{−n/3}; 2^{⌊2n/9⌋}·2^{−n/3} ≤ 2^{−n/9}
--   - reading: expected runtime Ω(2^{n/9}) → expected number of runs ≥ 2^{n/9−1}; reason: the remark derives exactly the bound 2^{−n/9}·2^{⌊2n/9⌋} ≥ 2^{n/9−1} on the expected number of runs (p. 5)
--   - reading: several runs of the algorithm of [Sim26], for retries and amplification, terminating when sufficiently many runs output a bit → a multi-run algorithm in which each run measures a fresh copy of ρ^{(3)}_d with a POVM chosen from the classical transcript of earlier run outputs, and a halting rule on the transcript outputs the final bit; reason: runs draw fresh samples of the same secret and pass on only their outputs in {restart, 0, 1}; this is the setting of the remark's truncation and hybrid argument
--   - generalization: the paper assumes the probability of restart is strictly less than 1 (so the algorithm terminates with probability 1) → no such hypothesis; every multi-run algorithm, including non-terminating ones; reason: the remark uses the assumption only to obtain termination; without termination the expected number of runs is ∞ and the first alternative holds, so the paper's case is covered
--   - generalization: one run outputs one of {restart, 0, 1} and continues with Steps 4-7 of [Sim26] → one run is an arbitrary POVM with an arbitrary finite output set U on the Step-3 system, chosen adaptively from the transcript; the halting rule may be any function of the transcript (halting before any run allowed); reason: Simon's runs with U = {restart, 0, 1} and his stopping rule are one instance; the per-run bound of Corollary 2.2 holds for every such POVM
--   - generalization: L = m/(c log n) blocks of s = c log n coordinates and r = log n summary bits (tacitly integers) → arbitrary naturals L, s, r with m = L·s, 2^r ≤ n and 2^s ≤ n^c (c real); reason: the hypotheses of the published Corollary 2.2; r = log n and s = c log n satisfy them when these are integers
--   - reading: "two secrets d0, d1 with opposite least-significant bits" → d₀, d₁ ∈ Z_N with d₀.val % 2 = 0 and d₁.val % 2 = 1; reason: the order of the two secrets is immaterial (the conclusion is symmetric in d₀, d₁); same convention as the published Corollary 2.2
--   - reading: Simon's Step-3 state after discarding y (and z) → the published rho3 with y discarded and z kept as a classical register; reason: a POVM may ignore z (Remark 2.5), so algorithms that discard z are covered
--   - encoding: statistical distance of the eventual output distributions; probabilities and expectations → max over S ⊆ {0,1} of |Pr_{d₀}[out ∈ S] − Pr_{d₁}[out ∈ S]| on the sub-probability output laws, all in ℝ≥0∞ (|a − b| as (a − b) ⊔ (b − a)); reason: Lean convention; equals the statistical distance of the output laws, and for a.s. terminating algorithms |Pr_{d₀}[out = 1] − Pr_{d₁}[out = 1]|
-- source:
--   Gupte, Ragavan, Zhandry, A Fourier-Label Information-Loss Barrier for Dihedral Coset Algorithms, arXiv:2609.40062v1, Remark 2.4 (Post-selection technicalities), pp. 5-6

import Mathlib
import Definitions.hex_90.hex_77.Def_ShadowTomography_QuantumLB_POVM
import Definitions.hex_36.hex_b5.Def_DCPFourierNoGo_SimonStep3
import Definitions.hex_a6.hex_f7.Def_DCPFourierNoGo_Faithfulness_MultiRun

namespace DCPFourierNoGo.Faithfulness

open scoped ENNReal

/-- **Remark 2.4 (Post-selection technicalities)** (arXiv:2609.40062v1, pp. 5-6). Under the
hypotheses of Corollary 2.2 (`n ≥ 1`, `N = 2^n`, `m = L·s` samples in `L` blocks of `s`
coordinates with `r`-bit summaries, `2^r ≤ n`, `2^s ≤ n^c`), let `d₀, d₁ ∈ Z_N` have
least-significant bits `0` and `1`. For every multi-run algorithm whose runs each act on a fresh
copy of Simon's Step-3 state `ρ^{(3)}_d` (retries and amplification, adaptively on the classical
transcript), either the expected number of runs on `d₀` or on `d₁` is at least `2^{n/9 − 1}`,
or the eventual distinguishing advantage between `d₀` and `d₁` is at most
`4 m n^{c+1} 2^{−n/9} + 2 · 2^{−n/9}` (= `poly(n) 2^{−n/9}`). -/
theorem remark_2_4 (n L s r : ℕ) (c : ℝ) (hn : 1 ≤ n) (hr : 2 ^ r ≤ n)
    (hs : (2 : ℝ) ^ s ≤ (n : ℝ) ^ c) (d₀ d₁ : ZMod (2 ^ n))
    (hd₀ : d₀.val % 2 = 0) (hd₁ : d₁.val % 2 = 1)
    {U : Type} [Fintype U] (A : MultiRunAlgorithm U (Step3Space r L s n)) :
    (ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 9 - 1)) ≤ A.expectedRuns (rho3 r d₀) ∨
        ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 9 - 1)) ≤ A.expectedRuns (rho3 r d₁)) ∨
      A.eventualAdvantage (rho3 r d₀) (rho3 r d₁) ≤
        ENNReal.ofReal (4 * ((L * s : ℕ) : ℝ) * (n : ℝ) ^ (c + 1) * (2 : ℝ) ^ (-(n : ℝ) / 9) +
          2 * (2 : ℝ) ^ (-(n : ℝ) / 9)) := by sorry

end DCPFourierNoGo.Faithfulness
