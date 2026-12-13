-- Prove2me | Theorems.hex_0e.hex_7d.Thm_PauliPureTomo_lemma_22
-- name    : PauliPureTomo.lemma_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:20.573317+00:00
-- url     : https://prove2.me/theorems/0e7d79d4-4d39-5ab0-a8d0-62dcf20c5295
-- title:
--   Lemma 22 (corrected: constants and one-stream $L$) — $\mathbb E[\hat r_{j,t}\mid k_{j,t}]=v_{k_{j,t}}^2z_{j,t}+O(\alpha^2)$
-- statement:
--   There is $K_0$ such that for every $K\ge K_0$ there is $C>0$ such that for all $\alpha\in(0,1)$, every $j\le J$ and every $t$: conditioned on $k_{j,t}$,
--   $$\big|\mathbb E[\hat r_{j,t}]-v_{k_{j,t}}^2\,z_{j,t}\big|\le C\alpha^2,\qquad z_{j,t}=\Pr[L(v_{k_{j,t}})=j\mid k_{j,t}].$$
--
--   Differences from the source:
--   - correction: constants $m_0=2000\log(1/\alpha)$ (Alg. 3), $m_0=1000\log(1/\alpha)$, $n_0=m_0/4$ (Alg. 4), $n_0=1000\log(1/\alpha^2)$ (proof of Lemma 19) → one parameter $K$: $n_0=K\lceil\log(1/\alpha)\rceil$, $m_0=4n_0$; the statement holds for all $K\ge K_0$; reason: the printed constants are mutually inconsistent and too small for Lemma 20 (with $m_0=1000\ln(1/\alpha)$, $v_k=0$: failure $\approx\alpha^{0.31}$, not $O(\alpha^2)$); the paper itself says “for small enough absolute constants in the algorithm” (p. 23). Excluded: the printed numerical constants
--   - correction: $L(x)$ from fresh streams of $n_b=4^Jn_0$ samples per level → $L(x)$ from one i.i.d. stream, $\bar Y_b$ the mean of its first $4^bn_0$ entries; reason: Level-Check uses nested prefixes of one stream and the coupling “$Z_{j,t}$ has the same distribution as $\mathbf 1[L(v_{k_{j,t}})=j]$” (p. 20) holds only for this $L$; the paper calls $L$ “the infinite version of Level-Check” (p. 19)
--   - reading: $\mathbb E[\hat r_{j,t}]=v^2z+O(\alpha^2)$ → $|\mathbb E[\hat r_{j,t}]-v^2z|\le C\alpha^2$ with $C$ depending only on $K$; reason: Section 5.2’s $O(\cdot)$ are uniform in $N,v,j,t$
--   - encoding: conditioned on $k_{j,t}$ (so on $x=v_{k_{j,t}}$) → for every fixed $x\in[-1,1]$, the samples of the pair $(j,t)$ i.i.d. Rademacher of mean $x$; reason: conditioning on $k_{j,t}$ fixes $x=v_{k_{j,t}}$, which can be any point of $[-1,1]$
--   - encoding: $J=\log_2(1/\alpha)$, $T_j=\alpha^{-2}/4^j$ → $J=\lceil\log_2(1/\alpha)\rceil$, $T_j=\lceil\alpha^{-2}/4^j\rceil$; reason: loop bounds must be integers
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Lemma 22, p. 21

import Mathlib
import Definitions.hex_ad.hex_af.Def_PauliPureTomo_levelOf

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo
open LindbladTolerant.Testing

/-- Lemma 22, arXiv:2601.04444v2, p. 21 (repaired constants and `L`): conditioned on `k_{j,t}`
(`x = v_{k_{j,t}}`), `E[r̂_{j,t}] = x² z_{j,t} + O(α²)` with `z_{j,t} = Pr[L(x) = j]`. -/
theorem lemma_22 :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1 →
      ∀ j ≤ levelsJ α, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        |radExp x (mLevel K α j) (rhatJT K α j) - x ^ 2 * levelProbAt K α x j| ≤ C * α ^ 2 := by sorry

end PauliPureTomo
