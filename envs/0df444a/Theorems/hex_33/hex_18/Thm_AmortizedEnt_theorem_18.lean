-- Prove2me | Theorems.hex_33.hex_18.Thm_AmortizedEnt_theorem_18
-- name    : AmortizedEnt.theorem_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:06.091646+00:00
-- url     : https://prove2.me/theorems/331898b6-1c59-59a5-b91b-70695f64d516
-- title:
--   Theorem 18 — $Q_{PPT,\leftrightarrow}(\mathcal N)\le R^A(\mathcal N)$
-- statement:
--   The PPT-assisted quantum capacity of a quantum channel $\mathcal N_{A\to B}$ cannot exceed its amortized Rains relative entropy:
--   $$Q_{PPT,\leftrightarrow}(\mathcal N)\le R^A(\mathcal N).$$
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - reading: an "(n, 2^{n(R−δ)}, ε) protocol" → an (n, K, ε) protocol with natural K ≥ 2^{n(R−δ)}; reason: 2^{n(R−δ)} is in general not an integer; this reading gives the largest capacity, so the upper bound keeps full strength
--   - reading: "T_{B'} ∘ N_{AB→A'B'} ∘ T_B" in the definition of a PPT channel P (p. 18) → T_{B'} ∘ P ∘ T_B CPTP, with P itself a channel; reason: the sentence defines P; the letter N is a notation slip
--   - encoding: values in [0, +∞] (entanglement quantities, capacities) → EReal; reason: Lean convention; the same values
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Theorem 18, p. 20 (PDF p. 20)

import Mathlib
import Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure
import Definitions.hex_f0.hex_71.Def_AmortizedEnt_Protocols

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Theorem 18** (arXiv:1707.07721v3, p. 20, Eq. (4.7)). The PPT-assisted quantum capacity of a
quantum channel cannot exceed its amortized Rains relative entropy: `Q_{PPT,↔}(N) ≤ R^A(N)`. -/
theorem theorem_18 {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B]
    (N : WildeQIT.QChannel A B) : pptCapacity N ≤ amortizedRains N := by sorry

end AmortizedEnt
