-- Prove2me | Theorems.hex_1a.hex_1b.Thm_BrandaoWitnessEnt_bsa_dual
-- name    : BrandaoWitnessEnt.bsa_dual
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:53:06.787915+00:00
-- url     : https://prove2.me/theorems/1a1b8506-7c62-515c-a3e3-cb33805857fd
-- title:
--   Dual representation of BSA (p. 4) — $BSA=E$ with $M=\{W\succeq-I\}$
-- statement:
--   Let $r\ge1$ and $\rho$ a density operator. $BSA(\rho)$ is the minimal $\lambda\in[0,1]$ with $\rho=(1-\lambda)\sigma+\lambda\,\delta\rho$, where $\sigma$ is $r$-separable and $\delta\rho$ is a density operator (Eq. (16)). It equals
--   $$\max\big\{0,-\inf\{\operatorname{Re}\operatorname{Tr}(W\rho):W\text{ an }r\text{-witness},\ W\succeq-I\}\big\}.$$
--
--   Differences from the source:
--   - generalization: separability with respect to the fully separable states (r = 1) → every separability level r of Eq. (3) (witnesses positive on r-separable states); reason: r = 1 is the paper's statement; the paper defines the levels in Sec. II and uses them in Sec. IV (E^m)
--   - encoding: min over M = {W ∈ W | W ≥ −I} → sInf of the value set; reason: M is not compact, but Tr(Wρ) ≥ −1 on it, so the value set is bounded below and its infimum is the paper's optimum
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Dual representation of BSA (p. 4), p. 4

import Mathlib
import Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite
import Definitions.hex_f5.hex_2a.Def_BrandaoWitnessEnt_Robustness

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Dual representation of `BSA`** (p. 4). At every separability level `r ≥ 1` and for every
density operator `ρ`, the best separable approximation measure (Eq. (16)) equals the witnessed
entanglement with `M = {W ∈ W_r | W ⪰ −I}`. -/
theorem bsa_dual {k : ℕ} (d : Fin k → ℕ) (r : ℕ) (hr : 1 ≤ r) (ρ : Op d) (hρ : IsDensity ρ) :
    BSA r ρ = witnessedEnt r {W : Op d | (W + 1).PosSemidef} ρ := by sorry

end BrandaoWitnessEnt
