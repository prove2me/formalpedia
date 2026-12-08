-- Prove2me | Theorems.hex_43.hex_4e.Thm_AmortizedEnt_proposition_4
-- name    : AmortizedEnt.proposition_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:44.856166+00:00
-- url     : https://prove2.me/theorems/434e591e-307e-5467-a4ab-b7b0c271387f
-- title:
--   Proposition 4 (Convexity) — $E^A(\mathcal N^\lambda)\le\lambda E^A(\mathcal N^0)+(1-\lambda)E^A(\mathcal N^1)$
-- statement:
--   Let $E$ be an entanglement measure that is convex with respect to states. For all channels $\mathcal N^0,\mathcal N^1$ and $\lambda\in[0,1]$, with $\mathcal N^\lambda=\lambda\mathcal N^0+(1-\lambda)\mathcal N^1$,
--   $$E^A(\mathcal N^\lambda)\le\lambda E^A(\mathcal N^0)+(1-\lambda)E^A(\mathcal N^1).$$
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - reading: an entanglement measure is "any function of a bipartite quantum state" → an EReal-valued function that is finite (≠ ⊤) on states, besides LOCC monotone, zero on product states and non-negative; reason: the paper subtracts its values in (2.1) and treats them as real numbers
--   - encoding: the channel N^λ = λN⁰ + (1 − λ)N¹ → a channel Nl with Nl(X) = λN⁰(X) + (1 − λ)N¹(X) for every operator X; reason: the convex combination of two channels is a channel; the hypothesis names it
--   - encoding: values in [0, +∞] (entanglement quantities, capacities) → EReal; reason: Lean convention; the same values
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Proposition 4, p. 6 (PDF p. 6)

import Mathlib
import Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Proposition 4 (Convexity)** (arXiv:1707.07721v3, p. 6, Eq. (2.16)). If the entanglement
measure `E` is convex with respect to states, then for all channels `N⁰`, `N¹` and `λ ∈ [0, 1]`,
`E^A(N^λ) ≤ λ E^A(N⁰) + (1 − λ) E^A(N¹)`, where `N^λ = λN⁰ + (1 − λ)N¹`. -/
theorem proposition_4 {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B]
    (E : BipFun) (hE : IsEntanglementMeasure E) (hconv : IsConvexOnStates E)
    (N₀ N₁ Nl : WildeQIT.QChannel A B) (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hNl : ∀ X, Nl.apply X = (l : ℂ) • N₀.apply X + ((1 - l : ℝ) : ℂ) • N₁.apply X) :
    amortized E Nl ≤ (l : EReal) * amortized E N₀ + ((1 - l : ℝ) : EReal) * amortized E N₁ := by sorry

end AmortizedEnt
