-- Prove2me | Theorems.hex_16.hex_1b.Thm_GenEntropies_proposition_4_1
-- name    : GenEntropies.proposition_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:26.402741+00:00
-- url     : https://prove2.me/theorems/161bbf26-6a21-53a3-a263-f7961873f12f
-- title:
--   Proposition 4.1: $D^{\sqrt{2\epsilon}}_{\max}\le D^\epsilon_H\le D_{\max}$ and $H^{\sqrt{2\epsilon}}_{\min}(A|B)_\rho\ge H^\epsilon_H(A|B)_\rho\ge H_{\min}(A|B)_{\rho|\rho}$
-- statement:
--   Let $\rho\in\mathcal S(\mathcal H_{AB})$, $\sigma\in\mathcal P(\mathcal H_{AB})$ and $0<\varepsilon\le1$. Then
--   $$D^{\sqrt{2\varepsilon}}_{\max}(\rho\|\sigma)\le D^\varepsilon_H(\rho\|\sigma)\le D_{\max}(\rho\|\sigma)\quad(47)$$
--   $$H^{\sqrt{2\varepsilon}}_{\min}(A|B)_\rho\ge H^\varepsilon_H(A|B)_\rho\ge H_{\min}(A|B)_{\rho|\rho}\quad(48)$$
--   with $H^{r}_{\min}(A|B)_\rho$ the doubly optimized smooth min-entropy (13) and $H_{\min}(A|B)_{\rho|\rho}=-D_{\max}(\rho_{AB}\|1_A\otimes\rho_B)$ (50).
--
--   Differences from the source:
--   - reading: H^{√(2ε)}_min(A|B)_ρ in (48) → HminSmooth (√(2ε)) ρ, Eq. (13); reason: the variant used in (49); it is at least the variant (11) with σ_B = ρ_B
--   - reading: the ball B^{√(2ε)}(ρ) for ε > 1/2 → the subnormalized purified-distance ball with radius √(2ε) > 1 as printed; reason: no radius restriction is printed; D^r_max may then be −∞ and H^r_min +∞, consistent with the inequalities
--   - encoding: D^ε_H, D_min, D_max and the entropies as extended reals with the conventions of Eq. (5)-(14) left implicit → EReal values: D^ε_H = −∞ when no test is feasible and +∞ when the optimal type-II weight is 0; D_min = +∞ when √ρ√σ = 0; D_max = +∞ when no λ exists; smoothed and conditional entropies as sup/inf in EReal; reason: Lean convention; on every instance where the printed quantities are finite the values agree
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Proposition 4.1, p. 11

import Mathlib
import Definitions.hex_61.hex_10.Def_GenEntropies_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap Filter Topology

namespace GenEntropies

/-- Proposition 4.1, arXiv:1211.3141v2, p. 11, Eqs. (47)-(48). For a state `ρ` on `H_AB`, `σ ≥ 0`
on `H_AB` and `0 < ε ≤ 1`:
`D^{√(2ε)}_max(ρ‖σ) ≤ D^ε_H(ρ‖σ) ≤ Dmax(ρ‖σ)` and
`H^{√(2ε)}_min(A|B)_ρ ≥ H^ε_H(A|B)_ρ ≥ Hmin(A|B)_{ρ|ρ}`. -/
theorem proposition_4_1 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ σ : Matrix (a × b) (a × b) ℂ) (hρ : IsState ρ) (hσ : σ.PosSemidef) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    DmaxSmooth (Real.sqrt (2 * ε)) ρ σ ≤ DH ε ρ σ ∧ DH ε ρ σ ≤ Dmax ρ σ ∧
      HH ε ρ ≤ HminSmooth (Real.sqrt (2 * ε)) ρ ∧ HminSelf ρ ≤ HH ε ρ := by sorry

end GenEntropies
