-- Prove2me | Theorems.hex_14.hex_5d.Thm_BrandaoWitnessEnt_proposition_8
-- name    : BrandaoWitnessEnt.proposition_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:54:32.643685+00:00
-- url     : https://prove2.me/theorems/145db821-0663-5b2e-844f-1fce6da0cc43
-- title:
--   Proposition 8 — $E_{n:1}(\rho\otimes\rho)\le E_{n:1}(\rho)^2+2E_{n:1}(\rho)$ for $n\ge1$
-- statement:
--   For every density operator $\rho$ on $\mathbb C^a\otimes\mathbb C^b$ and every real $n\ge1$, with $\rho\otimes\rho$ regarded as a bipartite state across $AA':BB'$ and $E_{n:1}$ taken over the bipartite witnesses of that split,
--   $$E_{n:1}(\rho\otimes\rho)\le E_{n:1}(\rho)^2+2E_{n:1}(\rho).$$
--
--   Differences from the source:
--   - encoding: ρ ⊗ ρ → bipTensor ρ ρ, the tensor product regrouped across AA′ : BB′; reason: the paper treats ρ ⊗ ρ as a bipartite state of Alice's and Bob's two copies
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Proposition 8, p. 12

import Mathlib
import Definitions.hex_82.hex_85.Def_BrandaoWitnessEnt_Bipartite

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Proposition 8** (p. 12, Eq. (67)). For every density operator `ρ` on `ℂ^a ⊗ ℂ^b` and every
real `n ≥ 1`: `E_{n:1}(ρ ⊗ ρ) ≤ E_{n:1}(ρ)² + 2 E_{n:1}(ρ)`, with `ρ ⊗ ρ` a bipartite state across
`AA′ : BB′`. -/
theorem proposition_8 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n : ℝ) (hn : 1 ≤ n) (ρ : Matrix (a × b) (a × b) ℂ) (hρ : IsDensity ρ) :
    bipEnm n 1 (bipTensor ρ ρ) ≤ bipEnm n 1 ρ ^ 2 + 2 * bipEnm n 1 ρ := by sorry

end BrandaoWitnessEnt
