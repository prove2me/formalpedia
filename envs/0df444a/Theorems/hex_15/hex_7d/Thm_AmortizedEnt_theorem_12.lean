-- Prove2me | Theorems.hex_15.hex_7d.Thm_AmortizedEnt_theorem_12
-- name    : AmortizedEnt.theorem_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:40.197145+00:00
-- url     : https://prove2.me/theorems/157d98f0-8475-5ab6-8326-f52c54ee899a
-- title:
--   Theorem 12 — uniform continuity $|E^A(\mathcal N)-E^A(\mathcal M)|\le2\varepsilon\log_2|B|+g(\varepsilon)$ for $E_R$ and $R$
-- statement:
--   Let $\varepsilon\in[0,1]$ and let $\mathcal N_{A\to B}$, $\mathcal M_{A\to B}$ be channels with $\frac12\|\mathcal N-\mathcal M\|_\diamond\le\varepsilon$. For $E$ the relative entropy of entanglement and for $E$ the Rains relative entropy, the amortized quantities $E^A(\mathcal N)$, $E^A(\mathcal M)$ are finite and
--   $$|E^A(\mathcal N)-E^A(\mathcal M)|\le2\varepsilon\log_2|B|+g(\varepsilon),$$
--   $|B|$ the dimension of the channel output.
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - reading: |E^A(N) − E^A(M)| ≤ 2ε log₂|B| + g(ε) → E^A(N) ≠ ⊤, E^A(M) ≠ ⊤ and |toReal E^A(N) − toReal E^A(M)| ≤ 2ε log₂|B| + g(ε); reason: the absolute difference is of real numbers; the paper has their finiteness from Proposition 9, and stating it rules out the EReal junk value of ⊤ − ⊤
--   - encoding: "E refers to either E_R or R" → two conjuncts, one for amortizedREE and one for amortizedRains; reason: both measures are covered
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Theorem 12, p. 10 (PDF p. 10)

import Mathlib
import Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Theorem 12** (arXiv:1707.07721v3, p. 10, Eqs. (2.44)–(2.45)). Let `ε ∈ [0, 1]` and let
`N_{A→B}`, `M_{A→B}` be channels with `½‖N − M‖_⋄ ≤ ε`. For `E` the relative entropy of
entanglement and for `E` the Rains relative entropy, the amortized versions are finite and
`|E^A(N) − E^A(M)| ≤ 2ε log₂|B| + g(ε)`. -/
theorem theorem_12 {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B]
    (N M : WildeQIT.QChannel A B) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h : halfDiamondDist N M ≤ ε) :
    (amortizedREE N ≠ ⊤ ∧ amortizedREE M ≠ ⊤ ∧
      |(amortizedREE N).toReal - (amortizedREE M).toReal| ≤
        2 * ε * Real.logb 2 (Fintype.card B) + gFun ε) ∧
    (amortizedRains N ≠ ⊤ ∧ amortizedRains M ≠ ⊤ ∧
      |(amortizedRains N).toReal - (amortizedRains M).toReal| ≤
        2 * ε * Real.logb 2 (Fintype.card B) + gFun ε) := by sorry

end AmortizedEnt
