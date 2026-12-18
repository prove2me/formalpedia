-- Prove2me | Theorems.hex_28.hex_1d.Thm_ThermalMPSChain_corollary_2_2
-- name    : ThermalMPSChain.corollary_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:54:56.597476+00:00
-- url     : https://prove2.me/theorems/281d1720-8685-5f4a-9834-fbfadb90b8cd
-- title:
--   Corollary 2.2 — Schmidt number of g_β across every contiguous cut ≤ exp(exp(10Kβ̃)), independent of n
-- statement:
--   For every $0\le\beta<\infty$ and every geometrically $K$-local Hamiltonian $H$ on a chain of $n\ge1$ qubits (as in Theorem 2.1), the Gibbs state $g_\beta$ satisfies
--   $$\mathrm{SN}_{\{1,\dots,\ell\}:\{\ell+1,\dots,n\}}(g_\beta)\le\exp(\exp(c\tilde\beta)),\qquad c=10K,\ \tilde\beta=\max\{1,\beta\},$$
--   for every contiguous bipartition, $0\le\ell\le n$. The bound does not depend on $n$.
--
--   Differences from the source:
--   - reading: an n-qubit, one-dimensional local Hamiltonian → a geometrically K-local Hamiltonian on the line (`KLocalLine`), as in Theorem 2.1; reason: c = 10K refers to the locality K of Theorem 2.1's setting
--   - encoding: SN(σ) ≤ x (a minimum over unravelings) → for some natural r ≤ x, some finite unraveling into unit vectors has every Schmidt rank ≤ r (`SchmidtNumberLE`); reason: the Schmidt number is a natural number defined as a minimum; finite unravelings suffice (Carathéodory), so the statements are equivalent
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Corollary 2.2, p. 4 (PDF p. 6)

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_68.hex_04.Def_ThermalMPSChain_Entanglement
set_option autoImplicit false

open scoped BigOperators Matrix Nat

namespace ThermalMPSChain

open Classical

/-- **Corollary 2.2 (Entanglement is strictly finite).** arXiv:2602.13386v2, Corollary 2.2, p. 4.

For every inverse temperature `0 ≤ β < ∞` and every geometrically `K`-local Hamiltonian `H` on a
chain of `n ≥ 1` qubits, the Gibbs state `g_β` has Schmidt number at most `exp(exp(c β̃))`,
`c = 10K`, `β̃ = max{1, β}`, across every contiguous bipartition `{1, …, ℓ} : {ℓ+1, …, n}`,
`0 ≤ ℓ ≤ n`. The bound does not depend on `n`.

**Formalization Note.** `SN(g_β) ≤ x` for real `x` is written as: `SN(g_β) ≤ r` for some natural
`r ≤ x` (`SchmidtNumberLE`: some finite unraveling has all Schmidt ranks at most `r`). -/
theorem corollary_2_2 (n K : ℕ) (hn : 1 ≤ n) (H : KLocalLine n K) (β : ℝ) (hβ : 0 ≤ β) :
    ∀ ℓ ≤ n, ∃ r : ℕ, (r : ℝ) ≤ Real.exp (Real.exp (10 * (K : ℝ) * betaTilde β)) ∧
      SchmidtNumberLE (prefixFinset n ℓ) (gibbs H β) r := by sorry

end ThermalMPSChain
