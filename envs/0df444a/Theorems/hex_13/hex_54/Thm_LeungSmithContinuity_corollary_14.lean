-- Prove2me | Theorems.hex_13.hex_54.Thm_LeungSmithContinuity_corollary_14
-- name    : LeungSmithContinuity.corollary_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:10.971114+00:00
-- url     : https://prove2.me/theorems/13540638-8807-5de3-9beb-994005d85095
-- title:
--   Corollary 14: the quantum capacity is continuous; $|Q(\mathcal N)-Q(\mathcal M)|\le8\epsilon\log d_B+4H(\epsilon)$
-- statement:
--   Let $A'$, $B$ be finite-dimensional systems, $d_B=\dim B$, and let $Q$ be the operational quantum capacity (Definition 5: the supremum of the achievable rates of quantum codes). Then:
--
--   1. $Q$ is continuous on the set of channels $A'\to B$ with respect to the diamond norm: for every channel $\mathcal N$ and every $\eta>0$ there is $\delta>0$ such that $|Q(\mathcal N)-Q(\mathcal M)|<\eta$ for every channel $\mathcal M$ with $\|\mathcal N-\mathcal M\|_\diamond<\delta$.
--   2. For all channels $\mathcal N,\mathcal M:A'\to B$ and every $0\le\epsilon\le1$ with $\|\mathcal N-\mathcal M\|_\diamond\le\epsilon$,
--   $$|Q(\mathcal N)-Q(\mathcal M)|\le8\epsilon\log d_B+4H(\epsilon)\qquad\text{(Eq. (29))}.$$
--
--   Here $\log$ is base 2 and $H$ is the binary entropy.
--
--   Differences from the source:
--   - reading: $\|\mathcal N-\mathcal M\|_\diamond\le\epsilon$ with $H(\epsilon)$ the binary entropy, range of $\epsilon$ not stated → $0\le\epsilon\le1$; reason: $H(\epsilon)$ is the binary entropy of a probability and is defined only on $[0,1]$; the bound is stated for every $\epsilon$ in that domain
--   - encoding: Eq. (2): maximum over operators $X$ on $H_{in}\otimes H_{ref}$ with $\|X\|_1=1$ → published `WildeQIT.diamondNorm`: supremum over every finite reference dimension and every density operator of the full trace norm of the output difference; reason: for a difference of channels the maximum is attained on a pure state (as the paper remarks after Eq. (2)), so the values coincide
--   - encoding: "the capacity … is continuous" → $\forall\mathcal N\,\forall\eta>0\,\exists\delta>0\,\forall\mathcal M,\ \|\mathcal N-\mathcal M\|_\diamond<\delta\Rightarrow|F(\mathcal N)-F(\mathcal M)|<\eta$; reason: continuity with respect to the diamond-norm distance on the channels $A^\prime\to B$, the metric the paper uses
--   - encoding: channels are linear trace-preserving completely positive maps → Kraus representations `WildeQIT.QChannel`; reason: Choi–Kraus theorem: the same set of maps
--   - reading: "for all $\psi\in B(C_n)$, $\|D_n(\mathcal N^n(\psi))-\psi\|_1\le\epsilon$" → for every density operator $\psi$ on $C_n$; reason: the bound cannot hold for all operators (it is not scale invariant); the error criterion is for states, as in the paper\'s use of $\psi$
--   - encoding: quantum code $C_n\subset A^{\prime n}$ with decoding $D_n:B^n\to C_n$ → an isometry $V:\mathbb C^K\to A^{\prime\otimes n}$ ($V^\dagger V=I$, $C_n$ its range, $K\ge1$) and a decoding channel $B^{\otimes n}\to\mathbb C^K$, error $\|D(\mathcal N^{\otimes n}(V\psi V^\dagger))-\psi\|_1$; reason: the trace norm is invariant under the isometry identifying $\mathbb C^K$ with $C_n$
--   - encoding: finite-dimensional input system $A^\prime$ → finite nonempty index type for $A^\prime$; reason: excludes only the zero-dimensional input, which is not a quantum system
-- source:
--   Leung, Smith, Continuity of quantum channel capacities, arXiv:0810.4931v2, Corollary 14, p. 7

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_93.hex_a5.Def_WildeQIT_diamondNorm
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_a5.hex_e4.Def_LeungSmithContinuity_Capacities

namespace LeungSmithContinuity

/-- **Corollary 14** (arXiv:0810.4931v2, Sec. IV, p. 7). The quantum capacity of a quantum channel with
finite-dimensional output is continuous. Quantitatively, if `N, M : A' → B` where the dimension of
`B` is `d_B` and `‖N − M‖_⋄ ≤ ε`, then the capacities differ by at most
`8ε log d_B + 4H(ε)` (Eq. (29)).

Formalization note: two clauses, (i) continuity of the capacity at every channel in the
diamond-norm distance and (ii) the explicit bound for every `ε ∈ [0, 1]` (the domain of the binary
entropy `H`, in bits). The capacity is the operational one (supremum of achievable rates), not a
regularized formula. Systems are finite-dimensional (standing assumption of the paper outside
Sec. V); `A'` is nonempty. -/
theorem corollary_14 {A' B : Type} [Fintype A'] [DecidableEq A'] [Nonempty A'] [Fintype B]
    [DecidableEq B] :
    (∀ N : WildeQIT.QChannel A' B, ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ M : WildeQIT.QChannel A' B, WildeQIT.diamondNorm N M < δ →
        |quantumCapacity N - quantumCapacity M| < η) ∧
    (∀ (N M : WildeQIT.QChannel A' B) (ε : ℝ), 0 ≤ ε → ε ≤ 1 → WildeQIT.diamondNorm N M ≤ ε →
      |quantumCapacity N - quantumCapacity M| ≤
        8 * ε * Real.logb 2 (Fintype.card B) + 4 * WildeQIT.binaryEntropy ε) := by sorry

end LeungSmithContinuity
