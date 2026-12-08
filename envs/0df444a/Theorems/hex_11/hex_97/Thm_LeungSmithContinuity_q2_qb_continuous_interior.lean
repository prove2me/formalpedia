-- Prove2me | Theorems.hex_11.hex_97.Thm_LeungSmithContinuity_q2_qb_continuous_interior
-- name    : LeungSmithContinuity.q2_qb_continuous_interior
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:41.454479+00:00
-- url     : https://prove2.me/theorems/1197145b-c835-538b-b02e-2cb40d277b30
-- title:
--   Continuity of $Q_2$ and $Q_B$ on the interior of the set of channels with nonzero capacity (Sec. VI.A)
-- statement:
--   Consider the set of quantum channels taking $d_{in}$ to $d_{out}$ dimensions, with the diamond-norm distance, and let $Q_2$ and $Q_B$ be the operational quantum capacities with two-way, respectively back, classical assistance (Definitions 9 and 10).
--
--   1. If $\mathcal N$ lies in the interior of $\{Q_2>0\}$ (some open ball $B(\mathcal N,\Delta)$ of channels lies in $\{Q_2>0\}$), then $Q_2$ is continuous at $\mathcal N$: for every $\epsilon>0$ there is $\delta>0$ such that $|Q_2(\mathcal N')-Q_2(\mathcal N)|\le\epsilon$ for every channel $\mathcal N'\in B(\mathcal N,\delta)$.
--   2. The same holds for $Q_B$ on the interior of $\{Q_B>0\}$.
--
--   Differences from the source:
--   - reading: "for any metric chosen for the space of channels" → the diamond-norm distance; reason: all norm metrics on the finite-dimensional space of maps induce the same topology, and continuity at a point and the interior are topological notions
--   - encoding: interior of $\{Q_2(\mathcal N)>0\}$ in the set of channels taking $d_{in}$ to $d_{out}$ dimensions → $\exists\Delta>0$ such that every channel $\mathcal N^\prime$ with $\|\mathcal N-\mathcal N^\prime\|_\diamond<\Delta$ has $Q_2(\mathcal N^\prime)>0$ (same for $Q_B$); reason: the definition of the interior in the metric space of channels
--   - encoding: $n$-use protocol $A_0,M_{\to0},\mathcal N,B_1,M_{\leftarrow1},\dots,B_n,M_{\leftarrow n},A_n$ with arbitrary auxiliary systems → Kraus-form instruments over finite message alphabets and one finite Kraus index type, fixed finite memories starting in basis states, Bob\'s final decoding channel, $A_n$ omitted; reason: every protocol of the paper has this form (initial states and memory growth are realized by the first operations, $A_n$ acts only on Alice\'s discarded system), so the achievable rates are the same
--   - encoding: channels are linear trace-preserving completely positive maps → Kraus representations `WildeQIT.QChannel`; reason: Choi–Kraus theorem: the same set of maps
--   - encoding: $d_{in}$-dimensional input → finite nonempty index type for the input; reason: excludes only the zero-dimensional input
-- source:
--   Leung, Smith, Continuity of quantum channel capacities, arXiv:0810.4931v2, Continuity of Q2 and QB on the interior of the nonzero-capacity set (Sec. VI.A), pp. 9-10

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_93.hex_a5.Def_WildeQIT_diamondNorm
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_80.hex_21.Def_LeungSmithContinuity_Protocols

namespace LeungSmithContinuity

/-- **Continuity of `Q₂` and `Q_B` on the interior of the nonzero-capacity set** (arXiv:0810.4931v2,
Sec. VI.A, pp. 9-10). On the set of channels taking `d_in` to `d_out` dimensions, `Q₂` is continuous
at every channel `N` in the interior of `{Q₂ > 0}`: for every `ε > 0` there is `δ > 0` with
`|Q₂(N') − Q₂(N)| ≤ ε` for every channel `N'` in the open ball `B(N, δ)`. The same holds for `Q_B`
on the interior of `{Q_B > 0}`.

Formalization note: the metric is the diamond-norm distance (all norm metrics on the
finite-dimensional space of maps are equivalent, so this is the paper's "any metric"); the interior
is taken in the set of channels `Din → Dout`: `N` is interior when some ball `B(N, Δ)` of channels
lies in `{Q₂ > 0}` (resp. `{Q_B > 0}`). `Q₂`, `Q_B` are the operational capacities of
Definitions 9 and 10. -/
theorem q2_qb_continuous_interior {Din Dout : Type} [Fintype Din] [DecidableEq Din] [Nonempty Din]
    [Fintype Dout] [DecidableEq Dout] :
    (∀ N : WildeQIT.QChannel Din Dout,
      (∃ Δ : ℝ, 0 < Δ ∧ ∀ N' : WildeQIT.QChannel Din Dout, WildeQIT.diamondNorm N N' < Δ →
        0 < twoWayCapacity N') →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ N' : WildeQIT.QChannel Din Dout,
        WildeQIT.diamondNorm N N' < δ → |twoWayCapacity N' - twoWayCapacity N| ≤ ε) ∧
    (∀ N : WildeQIT.QChannel Din Dout,
      (∃ Δ : ℝ, 0 < Δ ∧ ∀ N' : WildeQIT.QChannel Din Dout, WildeQIT.diamondNorm N N' < Δ →
        0 < backCapacity N') →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ N' : WildeQIT.QChannel Din Dout,
        WildeQIT.diamondNorm N N' < δ → |backCapacity N' - backCapacity N| ≤ ε) := by sorry

end LeungSmithContinuity
