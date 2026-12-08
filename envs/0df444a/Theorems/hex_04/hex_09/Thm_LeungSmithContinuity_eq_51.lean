-- Prove2me | Theorems.hex_04.hex_09.Thm_LeungSmithContinuity_eq_51
-- name    : LeungSmithContinuity.eq_51
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:41.186899+00:00
-- url     : https://prove2.me/theorems/04090a24-0bef-5e6e-8e60-1db3d0e1e045
-- title:
--   Eq. (51): simulation bound $[p_1\log d/Q_2(\mathcal N)+(1-p_1)]\,Q_2(\mathcal N)\ge Q_2(\mathcal M)$ for $\mathcal M=p_1\mathcal M_1+(1-p_1)\mathcal N$, and the same for $Q_B$
-- statement:
--   Let $\mathcal N,\mathcal M,\mathcal M_1$ be quantum channels taking $d_{in}$ to $d_{out}$ dimensions, $d=\min(d_{in},d_{out})$, and $p_1\in[0,1]$ with $\mathcal M=p_1\mathcal M_1+(1-p_1)\mathcal N$ (Eq. (49)). If $Q_2(\mathcal N)>0$ then
--   $$\Big[p_1\frac{\log d}{Q_2(\mathcal N)}+(1-p_1)\Big]Q_2(\mathcal N)\ge Q_2(\mathcal M)\qquad\text{(Eq. (51))},$$
--   and if $Q_B(\mathcal N)>0$ then the same inequality holds with $Q_B$ in place of $Q_2$. Here $\log$ is base 2 and $Q_2$, $Q_B$ are the operational capacities of Definitions 9 and 10.
--
--   Differences from the source:
--   - generalization: $\mathcal M$ on the boundary of a ball $B(\mathcal N,\Delta)$ contained in the interior of $\{Q_2>0\}$, $\mathcal M_1$ chosen as in the text → any channels $\mathcal N,\mathcal M,\mathcal M_1$ with $\mathcal M=p_1\mathcal M_1+(1-p_1)\mathcal N$, $p_1\in[0,1]$, and $Q_2(\mathcal N)>0$; reason: the derivation of (51) uses only Eq. (49) and $Q_2(\mathcal N)>0$; the paper\'s situation is a special case
--   - reading: "Q2 and QB differ in the definition of the n-use protocol, and we will see that this difference does not affect the argument" (p. 9) → a second conjunct: the same inequality for $Q_B$ under $Q_B(\mathcal N)>0$; reason: the source asserts that the derivation applies to $Q_B$
--   - encoding: $\mathcal M=p_1\mathcal M_1+(1-p_1)\mathcal N$ as channels → $\mathcal M(X)=p_1\mathcal M_1(X)+(1-p_1)\mathcal N(X)$ for every operator $X$; reason: equality of the linear maps; the Kraus representations themselves need not agree
--   - encoding: $n$-use protocol $A_0,M_{\to0},\mathcal N,B_1,M_{\leftarrow1},\dots,B_n,M_{\leftarrow n},A_n$ with arbitrary auxiliary systems → Kraus-form instruments over finite message alphabets and one finite Kraus index type, fixed finite memories starting in basis states, Bob\'s final decoding channel, $A_n$ omitted; reason: every protocol of the paper has this form (initial states and memory growth are realized by the first operations, $A_n$ acts only on Alice\'s discarded system), so the achievable rates are the same
--   - encoding: channels are linear trace-preserving completely positive maps → Kraus representations `WildeQIT.QChannel`; reason: Choi–Kraus theorem: the same set of maps
-- source:
--   Leung, Smith, Continuity of quantum channel capacities, arXiv:0810.4931v2, Eq. (51), p. 10

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_93.hex_a5.Def_WildeQIT_diamondNorm
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_80.hex_21.Def_LeungSmithContinuity_Protocols

namespace LeungSmithContinuity

/-- **Eq. (51)** (arXiv:0810.4931v2, Sec. VI.A, p. 10). Let `N, M, M₁` be channels taking `d_in` to
`d_out` dimensions, `d = min(d_in, d_out)`, and `M = p₁M₁ + (1 − p₁)N` with `p₁ ∈ [0, 1]` (49).
If `Q₂(N) > 0` then `[p₁ log d / Q₂(N) + (1 − p₁)] Q₂(N) ≥ Q₂(M)`; the same holds for `Q_B`.

Formalization note: the convex combination is the identity of the maps `X ↦ M(X)` and
`X ↦ p₁M₁(X) + (1 − p₁)N(X)` on all operators. The paper's context (`M` on the boundary of a ball
`B(N, Δ)` inside `{Q₂ > 0}`) is not used by the derivation and is not assumed. -/
theorem eq_51 {Din Dout : Type} [Fintype Din] [DecidableEq Din] [Fintype Dout] [DecidableEq Dout]
    (N M M₁ : WildeQIT.QChannel Din Dout) (p₁ : ℝ) (hp₀ : 0 ≤ p₁) (hp₁ : p₁ ≤ 1)
    (hmix : ∀ X : Matrix Din Din ℂ,
      M.apply X = (p₁ : ℂ) • M₁.apply X + ((1 - p₁ : ℝ) : ℂ) • N.apply X) :
    (0 < twoWayCapacity N →
      (p₁ * Real.logb 2 (min (Fintype.card Din) (Fintype.card Dout) : ℕ) / twoWayCapacity N +
          (1 - p₁)) * twoWayCapacity N ≥ twoWayCapacity M) ∧
    (0 < backCapacity N →
      (p₁ * Real.logb 2 (min (Fintype.card Din) (Fintype.card Dout) : ℕ) / backCapacity N +
          (1 - p₁)) * backCapacity N ≥ backCapacity M) := by sorry

end LeungSmithContinuity
