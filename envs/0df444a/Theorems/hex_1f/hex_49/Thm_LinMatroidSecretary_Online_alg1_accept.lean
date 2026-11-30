-- Prove2me | Theorems.hex_1f.hex_49.Thm_LinMatroidSecretary_Online_alg1_accept
-- name    : LinMatroidSecretary.Online.alg1_accept
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:57:08.693992+00:00
-- url     : https://prove2.me/theorems/1f4933c5-54e9-476d-94d4-43f974d468c1
-- title:
--   Acceptance probability of Algorithm 1 at each step
-- statement:
--   Run Algorithm 1 with sample size $k$ on a ground set $R$ with value order and vectors $v$, arrival order $\sigma$ and decision vector $b$. At step $t$ (0-based, so $t+1$ elements have been observed), the acceptance probability of the arriving element $\sigma_t$ is
--   $$a_t=\begin{cases}0, & t+1\le k,\\[2pt] p_X\bigl(\sigma_t,\ \langle \mathrm{ALG}_t\rangle\bigr), & t+1>k,\end{cases}$$
--   where $X=\{\sigma_0,\dots,\sigma_t\}$ is the set of observed elements, $\langle\mathrm{ALG}_t\rangle=\langle v_{\sigma_s}: s<t,\ b_s=1\rangle$ is the span of the vectors accepted before step $t$, and $p_X$ is the table entry of $X$ (line 7 of Algorithm 1).
--
--   This identifies the ordinal online policy, which only sees the observed vectors, their comparison pattern and its own past decisions, with the paper's description of Algorithm 1 on labelled sets.
-- source:
--   K. Bérczi, S. Dughmi, V. Livanos, J. Soto, V. Verdugo, The Strong Secretary Conjecture is True for Linear Matroids, STOC 2027 submission #608, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/608.pdf, §2.2 Algorithm 1 (PDF p. 10), line 7

import Mathlib
import Definitions.hex_4c.hex_88.Def_LinMatroidSecretary_Online_Algorithm

namespace LinMatroidSecretary.Online

/-- At step `t` (0-based), Algorithm 1 rejects during the sample (`t + 1 ≤ k`), and otherwise
accepts the arriving element `σ_t` with probability `p_X(σ_t, ⟨ALG⟩)`, where `X` is the set of
the first `t + 1` arrivals and `⟨ALG⟩` is the span of the vectors accepted before step `t`. -/
theorem alg1_accept {F : Type*} [Field F] {d n : ℕ} {R : Type*} [Fintype R] [LinearOrder R]
    (k : ℕ) (v : R → Fin d → F) (σ : Fin n ≃ R) (b : Fin n → Bool) (t : Fin n) :
    acceptProb (alg1 (n := n) k) v σ b t =
      if (t : ℕ) + 1 ≤ k then 0
      else pSet v k (prefixSet σ ((t : ℕ) + 1)) (σ t)
        (Submodule.span F (v '' (prefixAlg σ b t : Set R))) := by sorry

end LinMatroidSecretary.Online
