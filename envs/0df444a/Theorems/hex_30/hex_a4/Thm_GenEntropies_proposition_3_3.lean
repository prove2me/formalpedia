-- Prove2me | Theorems.hex_30.hex_a4.Thm_GenEntropies_proposition_3_3
-- name    : GenEntropies.proposition_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:24.253609+00:00
-- url     : https://prove2.me/theorems/30a46bee-d133-55ce-8b25-8fa4f4177fb4
-- title:
--   Proposition 3.3 (data processing): $D^\epsilon_H(\mathcal E(\rho)\|\mathcal E(\sigma))\le D^\epsilon_H(\rho\|\sigma)$ for completely positive trace-non-increasing $\mathcal E$
-- statement:
--   For every completely positive, trace non-increasing linear map $\mathcal E:L(\mathcal H)\to L(\mathcal H')$, $\rho\in\mathcal S_\le(\mathcal H)$, $\sigma\succeq0$ and $0<\varepsilon\le1$: $D^\varepsilon_H(\mathcal E(\rho)\|\mathcal E(\sigma))\le D^\varepsilon_H(\rho\|\sigma)$.
--
--   Differences from the source:
--   - reading: ρ, σ and ε unstated → ρ ∈ S≤(H), σ ⪰ 0 as in definition (5), 0 < ε ≤ 1; reason: the arguments of D^ε_H as defined on p. 6 and the standing range of ε; E(ρ) may have trace below ε or 0, and D_H is then −∞ by the same formula
--   - reading: trace non-increasing (not defined in the paper) → Tr E(X) ≤ Tr X for every X ⪰ 0; reason: the standard meaning, parallel to the paper's trace preservation for X ∈ P(H) (p. 5)
--   - encoding: D^ε_H, D_min, D_max and the entropies as extended reals with the conventions of Eq. (5)-(14) left implicit → EReal values: D^ε_H = −∞ when no test is feasible and +∞ when the optimal type-II weight is 0; D_min = +∞ when √ρ√σ = 0; D_max = +∞ when no λ exists; smoothed and conditional entropies as sup/inf in EReal; reason: Lean convention; on every instance where the printed quantities are finite the values agree
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Proposition 3.3, p. 9

import Mathlib
import Definitions.hex_61.hex_10.Def_GenEntropies_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap Filter Topology

namespace GenEntropies

/-- Proposition 3.3 (Data processing inequality), arXiv:1211.3141v2, p. 9, Eq. (25). For a
completely positive, trace-non-increasing map `E`, `ρ ∈ S≤(H)`, `σ ≥ 0` and `0 < ε ≤ 1`:
`D^ε_H(E(ρ)‖E(σ)) ≤ D^ε_H(ρ‖σ)`. -/
theorem proposition_3_3 {d d' : Type*} [Fintype d] [DecidableEq d] [Fintype d']
    [DecidableEq d'] (E : MatrixMap d d' ℂ) (hE : E.IsCompletelyPositive)
    (hE' : IsTraceNonIncreasing E) (ρ σ : Matrix d d ℂ) (hρ : IsSubState ρ)
    (hσ : σ.PosSemidef) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    DH ε (E ρ) (E σ) ≤ DH ε ρ σ := by sorry

end GenEntropies
