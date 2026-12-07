-- Prove2me | Theorems.hex_48.hex_01.Thm_RandQLDPCGV_theorem_5_8
-- name    : RandQLDPCGV.theorem_5_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:38.074116+00:00
-- url     : https://prove2.me/theorems/4801237a-c7bd-5675-a246-21b37c167b63
-- title:
--   Theorem 5.8 — QLDPC codes approaching the stabilizer GV bound
-- statement:
--   Fix a prime $p$, a rational rate $\rho\in(0,1)$ and $\varepsilon>0$. There is an ensemble of $p$-ary QLDPC codes of rate $\rho$ with locality independent of the blocklength: there are a check-weight bound $w$, an unbounded set $B$ of blocklengths and, for each $N\in B$, a probability distribution over stabilizer codes $L\le\mathbb F_p^{2N}$ (isotropic, $\dim L=(1-\rho)N$) whose every code has checks of weight at most $w$. There are $c>0$ and $N_0$ such that for every $N\in B$ with $N\ge N_0$, a random code of the ensemble has relative distance greater than
--   $$H_{p^2}^{-1}\Big(\frac{1-\rho}{2}\Big)-\varepsilon$$
--   with probability at least $1-e^{-cN}$.
--
--   This places QLDPC codes, as a random ensemble, at the stabilizer Gilbert–Varshamov bound.
--
--   **Formalization Note** The ensemble is a probability distribution (`PMF`) on subspaces for each blocklength. Relative distance greater than $x$ means every $v\in L^{\perp_{\rm sym}}\setminus L$ has $p$-ary weight greater than $xN$.
--
--   Differences from the source:
--   - reading: "with probability 1 − exp(−Ω(n))" (n the outer blocklength) → ∃ c > 0, N_0: probability ≥ 1 − e^{−cN} for N ∈ B, N ≥ N_0; reason: N = n·n_inn with n_inn a constant, so exp(−Ω(n)) = exp(−Ω(N))
--   - reading: "an ensemble of p-ary QLDPC codes of rate ρ and locality independent of the blocklength" → an unbounded set B of blocklengths, a PMF over isotropic L ⩽ F_p^{2N} with dim L = (1 − ρ)N for each N ∈ B, one weight bound w for all codes; reason: an ensemble over a single or a bounded set of blocklengths would make the asymptotic claim empty
--   - encoding: relative distance > x → every v ∈ L^⊥ \ L has wt_p(v) > xN; reason: Lean convention; same instances
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Theorem 5.8, p. 25 (PDF 27)

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat

namespace RandQLDPCGV

/-- Theorem 5.8 (arXiv:2610.02648v1, p. 25; QLDPC codes approaching the stabilizer GV bound). Fix a
prime `p`, a rational rate `ρ ∈ (0,1)` and `ε > 0`. There is an ensemble of `p`-ary QLDPC codes of
rate `ρ` — for each blocklength `N` in an unbounded set, a probability distribution over isotropic
`L ⩽ F_p^{2N}` with `dim L = (1 − ρ)N`, all with checks of weight at most `w`, `w` independent of
`N` — such that a random code has relative distance greater than `H_{p²}^{-1}((1 − ρ)/2) − ε` with
probability at least `1 − exp(−c N)` for all large `N`. -/
theorem theorem_5_8 {p : ℕ} [Fact p.Prime] (ρ : ℚ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ w : ℕ, ∃ B : Set ℕ, ¬ BddAbove B ∧
    ∃ ens : (N : ℕ) → PMF (Submodule (ZMod p) (QV p (Fin N))),
      (∀ N ∈ B, ∀ L ∈ (ens N).support, IsIsotropic L ∧
        (Module.finrank (ZMod p) L : ℝ) = (1 - (ρ : ℝ)) * N ∧ HasChecksOfWeight wt L w) ∧
      ∃ c > 0, ∃ N₀ : ℕ, ∀ N ∈ B, N₀ ≤ N →
        1 - Real.exp (-c * N) ≤
          ((ens N).toOuterMeasure {L | DistGreater wt L ((deltaGV p ρ - ε) * N)}).toReal := by sorry

end RandQLDPCGV
