-- Prove2me | Theorems.hex_25.hex_3d.Thm_PauliPureTomo_lemma_21
-- name    : PauliPureTomo.lemma_21
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:25.809489+00:00
-- url     : https://prove2.me/theorems/253d53fe-3409-5e7d-825d-5939c7e86e31
-- title:
--   Lemma 21 (corrected: constants and one-stream $L$) — truncation is inactive on $Z_{j,t}=1$
-- statement:
--   There is $K_0$ such that for every $K\ge K_0$ there is $C>0$ such that for all $\alpha\in(0,1)$, every $j\le J$ and every $t$: conditioned on $k_{j,t}$, with probability at least $1-C\alpha^2$,
--   $$U_{j,t}Z_{j,t}=\tilde U_{j,t}Z_{j,t}.$$
--
--   Differences from the source:
--   - correction: constants $m_0=2000\log(1/\alpha)$ (Alg. 3), $m_0=1000\log(1/\alpha)$, $n_0=m_0/4$ (Alg. 4), $n_0=1000\log(1/\alpha^2)$ (proof of Lemma 19) → one parameter $K$: $n_0=K\lceil\log(1/\alpha)\rceil$, $m_0=4n_0$; the statement holds for all $K\ge K_0$; reason: the printed constants are mutually inconsistent and too small for Lemma 20 (with $m_0=1000\ln(1/\alpha)$, $v_k=0$: failure $\approx\alpha^{0.31}$, not $O(\alpha^2)$); the paper itself says “for small enough absolute constants in the algorithm” (p. 23). Excluded: the printed numerical constants
--   - correction: $L(x)$ from fresh streams of $n_b=4^Jn_0$ samples per level → $L(x)$ from one i.i.d. stream, $\bar Y_b$ the mean of its first $4^bn_0$ entries; reason: Level-Check uses nested prefixes of one stream and the coupling “$Z_{j,t}$ has the same distribution as $\mathbf 1[L(v_{k_{j,t}})=j]$” (p. 20) holds only for this $L$; the paper calls $L$ “the infinite version of Level-Check” (p. 19)
--   - reading: “with probability $1-O(\alpha^2)$” → probability $\ge1-C\alpha^2$ with $C$ depending only on $K$, uniform in $\alpha\in(0,1)$, $x$, $j$; reason: Section 5.2’s $O(\cdot)$ are uniform in $N$, $v$, $j$, $t$
--   - encoding: conditioned on $k_{j,t}$ (so on $x=v_{k_{j,t}}$) → for every fixed $x\in[-1,1]$, the samples of the pair $(j,t)$ i.i.d. Rademacher of mean $x$; reason: conditioning on $k_{j,t}$ fixes $x=v_{k_{j,t}}$, which can be any point of $[-1,1]$
--   - encoding: $J=\log_2(1/\alpha)$, $T_j=\alpha^{-2}/4^j$ → $J=\lceil\log_2(1/\alpha)\rceil$, $T_j=\lceil\alpha^{-2}/4^j\rceil$; reason: loop bounds must be integers
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Lemma 21, p. 20

import Mathlib
import Definitions.hex_ad.hex_af.Def_PauliPureTomo_levelOf

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo
open LindbladTolerant.Testing

/-- Lemma 21, arXiv:2601.04444v2, p. 20 (repaired constants): conditioned on `k_{j,t}`,
`U_{j,t} Z_{j,t} = Ũ_{j,t} Z_{j,t}` with probability `≥ 1 − Cα²`. -/
theorem lemma_21 :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1 →
      ∀ j ≤ levelsJ α, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        1 - C * α ^ 2 ≤ radProb x (mLevel K α j) (fun y =>
          uStat K α j y * levelCheck K α j y = uTilde K α j y * levelCheck K α j y) := by sorry

end PauliPureTomo
