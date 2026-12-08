-- Prove2me | Theorems.hex_02.hex_de.Thm_BrandaoWitnessEnt_eq_32
-- name    : BrandaoWitnessEnt.eq_32
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:41.162897+00:00
-- url     : https://prove2.me/theorems/02dea1e2-723e-5370-9ec3-4afdb0bd4e56
-- title:
--   Eq. (32) (corrected: equality, not strict) — at $\rho=(I-d(P^+)^{T_A})/(d^2-d)$, $E^{PPT}_{\infty:1}(\rho)=d\,N(\rho)$
-- statement:
--   For every $d\ge2$, let $\rho=(I-d(P^+)^{T_A})/(d^2-d)$ on $\mathbb C^d\otimes\mathbb C^d$. Then the second inequality of Proposition 4 holds with equality at $\rho$:
--   $$E^{PPT}_{\infty:1}(\rho)=d\,N(\rho)$$
--   (both sides equal $1$). The paper claims the inequality is strict there.
--
--   Differences from the source:
--   - correction: "The second inequality is strict for example on the state" (32) → E^{PPT}_{∞:1}(ρ) = d·N(ρ); reason: ρ^{T_A} = (I − dP⁺)/(d² − d) has the single negative eigenvalue −1/d, so N(ρ) = 1/d and dN(ρ) = 1. The swap F = (dP⁺)^{T_A} is a decomposable witness with F ⪯ I and −Tr(Fρ) = 1, so E^{PPT}_{∞:1}(ρ) ≥ 1, and Proposition 4 gives ≤ 1. Strictness fails for every d ≥ 2 (SDP at planning: 1.0000 for d = 2, 3, 4)
--   - encoding: d x d → hypothesis 2 ≤ d; reason: d² − d ≠ 0; for d = 1 the state is undefined
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Eq. (32), p. 6

import Mathlib
import Definitions.hex_82.hex_85.Def_BrandaoWitnessEnt_Bipartite
import Definitions.hex_bf.hex_71.Def_BrandaoWitnessEnt_Teleportation

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Eq. (32)** (p. 6), corrected. For every `d ≥ 2`, at `ρ = (I − d (P⁺)^{T_A})/(d² − d)` the
second inequality of Proposition 4 is an equality, `E^{PPT}_{∞:1}(ρ) = d·N(ρ)` (both equal `1`);
the paper calls it strict. -/
theorem eq_32 (d : ℕ) (hd : 2 ≤ d) :
    bipEPPTinf1 (antisymState d) = d * bipNegativity (antisymState d) := by sorry

end BrandaoWitnessEnt
