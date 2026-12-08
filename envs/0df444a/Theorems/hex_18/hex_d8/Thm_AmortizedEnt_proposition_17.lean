-- Prove2me | Theorems.hex_18.hex_d8.Thm_AmortizedEnt_proposition_17
-- name    : AmortizedEnt.proposition_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:04.424806+00:00
-- url     : https://prove2.me/theorems/18d81e46-f90f-5e6c-8e37-035caf87ecf7
-- title:
--   Proposition 17 — weak converse $(1-\varepsilon)\frac{\log_2M}n\le R^A(\mathcal N)+\frac1nh_2(\varepsilon)$
-- statement:
--   For every $(n,M,\varepsilon)$ PPT-assisted quantum communication protocol over a channel $\mathcal N$ (so $n\ge1$, $\varepsilon\in[0,1]$),
--   $$(1-\varepsilon)\frac{\log_2M}{n}\le R^A(\mathcal N)+\frac1nh_2(\varepsilon).$$
--   No relation between $\varepsilon$ and $M$ is assumed.
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - reading: "T_{B'} ∘ N_{AB→A'B'} ∘ T_B" in the definition of a PPT channel P (p. 18) → T_{B'} ∘ P ∘ T_B CPTP, with P itself a channel; reason: the sentence defines P; the letter N is a notation slip
--   - encoding: values in [0, +∞] (entanglement quantities, capacities) → EReal; reason: Lean convention; the same values
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Proposition 17, p. 20 (PDF p. 20)

import Mathlib
import Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure
import Definitions.hex_f0.hex_71.Def_AmortizedEnt_Protocols
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Proposition 17** (arXiv:1707.07721v3, p. 20, Eq. (4.6)). For every `(n, M, ε)` PPT-assisted
quantum communication protocol over a channel `N`,
`(1 − ε) (log₂ M)/n ≤ R^A(N) + (1/n) h₂(ε)`. -/
theorem proposition_17 {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B]
    (N : WildeQIT.QChannel A B) (n M : ℕ) (ε : ℝ) (h : IsPPTCode N n M ε) :
    (((1 - ε) * Real.logb 2 M / n : ℝ) : EReal) ≤
      amortizedRains N + ((WildeQIT.binaryEntropy ε / n : ℝ) : EReal) := by sorry

end AmortizedEnt
