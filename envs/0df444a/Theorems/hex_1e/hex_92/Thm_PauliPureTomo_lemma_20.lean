-- Prove2me | Theorems.hex_1e.hex_92.Thm_PauliPureTomo_lemma_20
-- name    : PauliPureTomo.lemma_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:54.571482+00:00
-- url     : https://prove2.me/theorems/1e92a051-7b16-51a1-91ab-24b9bdcd9c9e
-- title:
--   Lemma 20 (corrected: constants) — $\mu^{(1)},\mu^{(2)}$ are within $0.05\cdot2^{-j}$ of $v_{k_{j,t}}$
-- statement:
--   There is $K_0$ such that for every $K\ge K_0$ there is $C>0$ such that for all $\alpha\in(0,1)$, every $j\le J$ and every $t$: conditioned on $k_{j,t}$, with probability at least $1-C\alpha^2$,
--   $$|\mu^{(1)}-v_{k_{j,t}}|\le0.05\cdot2^{-j}\quad\text{and}\quad|\mu^{(2)}-v_{k_{j,t}}|\le0.05\cdot2^{-j},$$
--   where $\mu^{(1)},\mu^{(2)}$ are computed in Est-v-Squared.
--
--   Differences from the source:
--   - correction: constants $m_0=2000\log(1/\alpha)$ (Alg. 3), $m_0=1000\log(1/\alpha)$, $n_0=m_0/4$ (Alg. 4), $n_0=1000\log(1/\alpha^2)$ (proof of Lemma 19) → one parameter $K$: $n_0=K\lceil\log(1/\alpha)\rceil$, $m_0=4n_0$; the statement holds for all $K\ge K_0$; reason: the printed constants are mutually inconsistent and too small for Lemma 20 (with $m_0=1000\ln(1/\alpha)$, $v_k=0$: failure $\approx\alpha^{0.31}$, not $O(\alpha^2)$); the paper itself says “for small enough absolute constants in the algorithm” (p. 23). Excluded: the printed numerical constants
--   - reading: “with probability $1-O(\alpha^2)$” → probability $\ge1-C\alpha^2$ with $C$ depending only on $K$, uniform in $\alpha\in(0,1)$, $x$, $j$; reason: Section 5.2’s $O(\cdot)$ are uniform in $N$, $v$, $j$, $t$
--   - encoding: conditioned on $k_{j,t}$ (so on $x=v_{k_{j,t}}$) → for every fixed $x\in[-1,1]$, the samples of the pair $(j,t)$ i.i.d. Rademacher of mean $x$; reason: conditioning on $k_{j,t}$ fixes $x=v_{k_{j,t}}$, which can be any point of $[-1,1]$
--   - encoding: $J=\log_2(1/\alpha)$, $T_j=\alpha^{-2}/4^j$ → $J=\lceil\log_2(1/\alpha)\rceil$, $T_j=\lceil\alpha^{-2}/4^j\rceil$; reason: loop bounds must be integers
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Lemma 20, p. 20

import Mathlib
import Definitions.hex_ad.hex_af.Def_PauliPureTomo_levelOf

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo
open LindbladTolerant.Testing

/-- Lemma 20, arXiv:2601.04444v2, p. 20 (repaired constants): conditioned on `k_{j,t}`
(`x = v_{k_{j,t}}`), `|µ(1) − x|, |µ(2) − x| ≤ 0.05·2^{−j}` with probability `≥ 1 − Cα²`. -/
theorem lemma_20 :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1 →
      ∀ j ≤ levelsJ α, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        1 - C * α ^ 2 ≤ radProb x (mLevel K α j) (fun y =>
          |mu1 K α j y - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j ∧
            |mu2 K α j y - x| ≤ 0.05 * ((1 : ℝ) / 2) ^ j) := by sorry

end PauliPureTomo
