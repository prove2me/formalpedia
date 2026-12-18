-- Prove2me | Theorems.hex_42.hex_07.Thm_CliffStabSim_Update_proxy_exists
-- name    : CliffStabSim.Update.proxy_exists
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:31.349838+00:00
-- url     : https://prove2.me/theorems/420706da-336d-5aa9-bed4-522c8fad1983
-- title:
--   Sec. VII B — a valid set of Pauli proxies exists
-- statement:
--   Let $G_1,\dots,G_n$ with their factorizations be an admissible set (Definition 2) with dressing axes $Q$, with the generators chosen as primary generators and independent elements of $B_{\mathrm{init}}$ (p. 20). Then there are Hermitian Pauli operators $\hat P_{G_1},\dots,\hat P_{G_n}$ forming a valid set of Pauli proxies:
--
--   1. $[G_j,D]=\lambda I$ and $[\hat P_{G_j},D]=\lambda I$ with the same $\lambda\in\{\pm1\}$, for every possible Pauli dressing $D$ (Eq. (153));
--   2. $[\hat P_{G_i},\hat P_{G_j}]=I$ for all $i,j$ (Eq. (154));
--   3. the $\hat P_{G_j}$ are independent.
--
--   Valid proxies replace the Clifford generators by Pauli operators with the same commutation data, which reduces the simulation to a Pauli-stabilizer simulation.
--
--   Differences from the source:
--   - reading: valid set: Eqs. (153), (154) and 'independent Pauli operators' → IsValidProxySet also requires each proxy Hermitian; reason: the proxies must stabilize the input Pauli-stabilizer state of Algorithm 1 (p. 24); the constructed proxies (155) and the B_init generators are Hermitian
--   - reading: the generators 'consist of primary generators and independent elements of B_init' (p. 20) → hypothesis PrimaryChoice F (products of distinct primary generators ordered by index); reason: the standing choice of generators of Sec. VI C that the existence argument uses
-- source:
--   Takada, Bartlett, Williamson, Exact efficient simulation of noisy logical magic states using Clifford stabilizers, arXiv:2609.16929v1, Sec. VII B, Eqs. (153)-(155), p. 23; choice of generators, Sec. VI C, p. 20

import Mathlib
import Definitions.hex_9a.hex_ab.Def_CliffStabSim_Update_Proxy

open Matrix

namespace CliffStabSim.Update

/-- Sec. VII B (arXiv:2609.16929v1, p. 23): for an admissible set of generators chosen as primary
generators and independent elements of `B_init`, a valid set of Pauli proxies (Eqs. (153),
(154), independence) exists. -/
theorem proxy_exists {n : ℕ} (F : FactoredGens n) (Q : Fin n → ZMod 2 × ZMod 2)
    (hA : Admissible F Q) (hchoice : PrimaryChoice F) :
    ∃ P : Fin n → Op n, IsValidProxySet F P := by sorry

end CliffStabSim.Update
