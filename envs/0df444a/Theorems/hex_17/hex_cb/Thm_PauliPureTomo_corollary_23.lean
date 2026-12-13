-- Prove2me | Theorems.hex_17.hex_cb.Thm_PauliPureTomo_corollary_23
-- name    : PauliPureTomo.corollary_23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:05.207379+00:00
-- url     : https://prove2.me/theorems/17cb5db3-282a-5541-9672-bf46798e3263
-- title:
--   Corollary 23 (corrected: constants and one-stream $L$) — $\mathbb E[\hat r_j]=r_j+O(\alpha^2)$
-- statement:
--   There is $K_0$ such that for every $K\ge K_0$ there is $C>0$ such that for all $\alpha\in(0,1)$, $N\ge1$, $v\in[-1,1]^N$ and every level $j\in\{0,\dots,J\}$,
--   $$\Big|\mathbb E[\hat r_j]-\mathbb E_{k\sim[N]}\big[v_k^2\,\mathbf 1[L(v_k)=j]\big]\Big|\le C\alpha^2 .$$
--
--   Differences from the source:
--   - correction: constants $m_0=2000\log(1/\alpha)$ (Alg. 3), $m_0=1000\log(1/\alpha)$, $n_0=m_0/4$ (Alg. 4), $n_0=1000\log(1/\alpha^2)$ (proof of Lemma 19) → one parameter $K$: $n_0=K\lceil\log(1/\alpha)\rceil$, $m_0=4n_0$; the statement holds for all $K\ge K_0$; reason: the printed constants are mutually inconsistent and too small for Lemma 20 (with $m_0=1000\ln(1/\alpha)$, $v_k=0$: failure $\approx\alpha^{0.31}$, not $O(\alpha^2)$); the paper itself says “for small enough absolute constants in the algorithm” (p. 23). Excluded: the printed numerical constants
--   - correction: $L(x)$ from fresh streams of $n_b=4^Jn_0$ samples per level → $L(x)$ from one i.i.d. stream, $\bar Y_b$ the mean of its first $4^bn_0$ entries; reason: Level-Check uses nested prefixes of one stream and the coupling “$Z_{j,t}$ has the same distribution as $\mathbf 1[L(v_{k_{j,t}})=j]$” (p. 20) holds only for this $L$; the paper calls $L$ “the infinite version of Level-Check” (p. 19)
--   - reading: $\mathbb E[\hat r_j]=\mathbb E_k[\cdot]+O(\alpha^2)$, “for each $j$” → $|\cdot|\le C\alpha^2$ for each $j\le J$, $C$ depending only on $K$; reason: $\hat r_j$ is defined only for $j\le J$ (Algorithm 4); the expectation $\mathbb E_k$ also averages the randomness of $L$
--   - encoding: $v\in[-1,1]^N$ → $N\ge1$; reason: $\mathbb E_{k\sim[N]}$ needs $[N]\neq\emptyset$
--   - encoding: $J=\log_2(1/\alpha)$, $T_j=\alpha^{-2}/4^j$ → $J=\lceil\log_2(1/\alpha)\rceil$, $T_j=\lceil\alpha^{-2}/4^j\rceil$; reason: loop bounds must be integers
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Corollary 23, p. 21

import Mathlib
import Definitions.hex_ad.hex_af.Def_PauliPureTomo_levelOf

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo
open LindbladTolerant.Testing

/-- Corollary 23, arXiv:2601.04444v2, p. 21 (repaired constants and `L`):
`E[r̂_j] = E_{k∼[N]}[v_k² 1[L(v_k) = j]] + O(α²)` for each level `j ≤ J`. -/
theorem corollary_23 :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1 →
      ∀ (N : ℕ), 1 ≤ N → ∀ v : Fin N → ℝ, (∀ k, v k ∈ Set.Icc (-1 : ℝ) 1) →
        ∀ j ≤ levelsJ α, |rhatLevelExp K α v j - rTrue K α v j| ≤ C * α ^ 2 := by sorry

end PauliPureTomo
