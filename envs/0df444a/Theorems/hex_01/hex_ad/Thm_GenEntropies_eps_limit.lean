-- Prove2me | Theorems.hex_01.hex_ad.Thm_GenEntropies_eps_limit
-- name    : GenEntropies.eps_limit
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:57.413816+00:00
-- url     : https://prove2.me/theorems/01ad5029-414c-59b2-a379-0df9f6bb1358
-- title:
--   $\lim_{\epsilon\to0}H^\epsilon_H(A|B)_\rho=H_{\min}(A|B)_{\rho|\rho}$; for trivial $B$ or $\rho_A\otimes\rho_B$ it is $-\log\|\rho_A\|_\infty$ (15)
-- statement:
--   (i) For $\rho_{AB}\in\mathcal S_{\le}(\mathcal H_{AB})$, $H^\varepsilon_H(A|B)_\rho\to H_{\min}(A|B)_{\rho|\rho}=-D_{\max}(\rho_{AB}\|1_A\otimes\rho_B)$ as $\varepsilon\to0^+$. (ii) For a trivial system $B$ and a state $\rho_A$: $\lim_{\varepsilon\to0}H^\varepsilon_H(A)_\rho=H_{\min}(A)_\rho=-\log\|\rho_A\|_\infty$ (15). (iii) For $\rho_{AB}=\rho_A\otimes\rho_B$ the limit $H_{\min}(A|B)_{\rho|\rho}$ equals $-\log\|\rho_A\|_\infty$.
--
--   Differences from the source:
--   - reading: a trivial B system → B = ℂ^1 (index type Unit), the state ρ_A ⊗ 1; reason: the paper's "take B to be a trivial system"
--   - reading: ‖ρ_A‖_∞ → λ_max(ρ_A), the largest eigenvalue; reason: the operator norm of a positive semidefinite operator
--   - reading: H_min(A)_ρ in (15) → Hmin (ρ_A ⊗ 1_Unit), Eq. (13) at ε = 0 with trivial B; reason: "the non-smoothed versions … are given by setting ε = 0" (p. 7)
--   - encoding: lim_{ε→0} → Tendsto on the right neighbourhood 𝓝[>] 0 in EReal; reason: H^ε_H is defined only for ε > 0
--   - encoding: D^ε_H, D_min, D_max and the entropies as extended reals with the conventions of Eq. (5)-(14) left implicit → EReal values: D^ε_H = −∞ when no test is feasible and +∞ when the optimal type-II weight is 0; D_min = +∞ when √ρ√σ = 0; D_max = +∞ when no λ exists; smoothed and conditional entropies as sup/inf in EReal; reason: Lean convention; on every instance where the printed quantities are finite the values agree
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Limit ε → 0, Section 3.2 and Eq. (15) (p. 7)

import Mathlib
import Definitions.hex_61.hex_10.Def_GenEntropies_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap Filter Topology

namespace GenEntropies

/-- The limit `ε → 0`, arXiv:1211.3141v2, Section 3.2 and Eq. (15), p. 7.
(i) For `ρ_AB ∈ S≤(H_AB)`, `H^ε_H(A|B)_ρ → Hmin(A|B)_{ρ|ρ} = −Dmax(ρ_AB‖1_A ⊗ ρ_B)` as `ε → 0⁺`.
(ii) For a trivial system `B` (`B = ℂ^1`) and a state `ρ_A`, `H^ε_H(A)_ρ → −log ‖ρ_A‖_∞` and
`Hmin(A)_ρ = −log ‖ρ_A‖_∞`. (iii) For `ρ_AB = ρ_A ⊗ ρ_B`, the limit
`Hmin(A|B)_{ρ|ρ}` equals `−log ‖ρ_A‖_∞`. Here `‖ρ_A‖_∞ = λ_max(ρ_A)`. -/
theorem eps_limit {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (ρA : Matrix a a ℂ) (ρB : Matrix b b ℂ) :
    (IsSubState ρ → Tendsto (fun ε : ℝ => HH ε ρ) (𝓝[>] 0) (𝓝 (HminSelf ρ))) ∧
      (IsState ρA →
        Tendsto (fun ε : ℝ => HH ε (ρA ⊗ₖ (1 : Matrix Unit Unit ℂ))) (𝓝[>] 0)
            (𝓝 (negLog2 (ENNReal.ofReal (lambdaMax ρA)))) ∧
          Hmin (ρA ⊗ₖ (1 : Matrix Unit Unit ℂ)) = negLog2 (ENNReal.ofReal (lambdaMax ρA))) ∧
      (IsState ρA → IsState ρB →
        HminSelf (ρA ⊗ₖ ρB) = negLog2 (ENNReal.ofReal (lambdaMax ρA))) := by sorry

end GenEntropies
