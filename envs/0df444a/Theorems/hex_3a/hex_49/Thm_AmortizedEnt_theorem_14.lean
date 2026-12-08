-- Prove2me | Theorems.hex_3a.hex_49.Thm_AmortizedEnt_theorem_14
-- name    : AmortizedEnt.theorem_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:39.632604+00:00
-- url     : https://prove2.me/theorems/3a491f09-add3-5279-8b9f-fb2ab0cec20d
-- title:
--   Theorem 14 — $P^\leftrightarrow(\mathcal N)\le E^A_R(\mathcal N)$
-- statement:
--   The secret-key-agreement capacity of a quantum channel $\mathcal N_{A\to B}$ cannot exceed its amortized relative entropy of entanglement:
--   $$P^\leftrightarrow(\mathcal N)\le E^A_R(\mathcal N).$$
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - reading: an "(n, 2^{n(R−δ)}, ε) protocol" → an (n, K, ε) protocol with natural K ≥ 2^{n(R−δ)}; reason: 2^{n(R−δ)} is in general not an integer; this reading gives the largest capacity, so the upper bound keeps full strength
--   - reading: (n, K, ε) defined by criterion (3.11) for the purified protocol → criterion (3.13): F(ω_{K_AS_AK_BS_B}, γ) ≥ 1 − ε for a private state γ, shields arbitrary local outputs of the final LOCC channel; reason: the paper states (3.11) and (3.13) are fully equivalent; every purified protocol's shields are local outputs, so the class contains the paper's
--   - encoding: values in [0, +∞] (entanglement quantities, capacities) → EReal; reason: Lean convention; the same values
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Theorem 14, p. 18 (PDF p. 18)

import Mathlib
import Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure
import Definitions.hex_f0.hex_71.Def_AmortizedEnt_Protocols

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Theorem 14** (arXiv:1707.07721v3, p. 18, Eq. (3.30)). The secret-key-agreement capacity of
a quantum channel cannot exceed its amortized relative entropy of entanglement:
`P^↔(N) ≤ E^A_R(N)`. -/
theorem theorem_14 {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B]
    (N : WildeQIT.QChannel A B) : skaCapacity N ≤ amortizedREE N := by sorry

end AmortizedEnt
