-- Prove2me | Theorems.hex_42.hex_3c.Thm_RainsStrongConverse_proposition_4
-- name    : RainsStrongConverse.proposition_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:17.748309+00:00
-- url     : https://prove2.me/theorems/423c771d-1c5a-57ce-a6ab-051046ddee93
-- title:
--   Proposition 4 — one-shot fidelity bound $F(\mathcal C,\mathcal N)\le2^{-((\alpha-1)/\alpha)(\log|\mathcal C|-\widetilde R_\alpha(\mathcal N))}$ for CPPP assisted codes
-- statement:
--   Let $\mathcal N$ be a channel. Every CPPP assisted EG code $\mathcal C$ on $\mathcal N$ satisfies, for all $\alpha>1$,
--   $$F(\mathcal C,\mathcal N)\ \le\ 2^{-\left(\frac{\alpha-1}{\alpha}\right)\left(\log|\mathcal C|-\widetilde R_\alpha(\mathcal N)\right)}.$$
--   In the Lean statement the bound is asserted with $\widetilde R_\alpha(\mathcal N)$ replaced by any real $t\ge\widetilde R_\alpha(\mathcal N)$.
--
--   Differences from the source:
--   - encoding: the exponent containing R̃α(N) → the bound for every real t ≥ R̃α(N); reason: R̃α(N) is an extended real; the right side is increasing in t, so the family of bounds is equivalent to (43) at t = R̃α(N) when it is finite (and trivial when it is +∞)
--   - reading: LOCC operations, defined only by citation of [37], [38] → finite-round LOCC: the closure of one-way rounds (finite instrument on one side, conditioned channel on the other) under composition; reason: the paper gives no definition; this is the standard finite-round class of [37], [38]
--   - encoding: a fixed maximally entangled state Φ of Schmidt rank M → the standard-basis vector M^{-1/2} Σ_x |x⟩|x⟩; reason: any fixed choice differs by a local unitary, which an LOCC decoder absorbs
--   - encoding: real-valued quantities, with +∞ where a support condition fails → EReal values for D, D̃α, R, R̃α, I_c and the capacities; reason: Lean convention; extended reals carry +∞ and keep empty infima/suprema from defaulting to 0; same instances
--   - encoding: sup over finite reference systems R (pure φ_RA for I_c, states ρ_RA otherwise) → sup over R = ℂ^k, k ∈ ℕ; reason: every finite system is some ℂ^k up to relabelling, which changes no entropy or divergence value; same instances
--   - encoding: auxiliary systems Ã, B̃ of arbitrary dimension chosen by the code → Ã = ℂ^{ta}, B̃ = ℂ^{tb} with ta, tb ∈ ℕ chosen by the code; reason: every finite system is some ℂ^k up to relabelling; same codes
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Proposition 4, p. 6

import Mathlib
import Definitions.hex_46.hex_59.Def_RainsStrongConverse_Entropies
import Definitions.hex_16.hex_2b.Def_RainsStrongConverse_Codes

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace RainsStrongConverse

/-- arXiv:1406.2946v4, Proposition 4 (p. 6): every CPPP assisted EG code `C` on a channel `N`
satisfies, for all `α > 1`, `F(C,N) ≤ 2^{−((α−1)/α)(log|C| − R̃_α(N))}` (43). Stated for every real
`t ≥ R̃_α(N)` (the bound is increasing in `t`; `t = R̃_α(N)` when it is finite). -/
theorem proposition_4 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (N : QMap a b) (hN : IsCPTP N) (C : EGCode a b)
    (hC : C.Admissible .cppp) (α : ℝ) (hα : 1 < α) (t : ℝ) (ht : renyiRainsInfo α N ≤ t) :
    fidelity C N ≤ (2 : ℝ) ^ (-((α - 1) / α) * (Real.logb 2 C.M - t)) := by sorry

end RainsStrongConverse
