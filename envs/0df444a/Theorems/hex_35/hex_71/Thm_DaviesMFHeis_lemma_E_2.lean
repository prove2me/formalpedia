-- Prove2me | Theorems.hex_35.hex_71.Thm_DaviesMFHeis_lemma_E_2
-- name    : DaviesMFHeis.lemma_E_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:27.522916+00:00
-- url     : https://prove2.me/theorems/3571cf50-36f8-579e-a9da-7ed88e3596ca
-- title:
--   Lemma E.2 — $\|[A_1A_2,O]\|_\rho^2\le2c_\beta^2(\|[A_1,O]\|_\rho^2+\|[A_2,O]\|_\rho^2)$ under complex-time bounds
-- statement:
--   **Lemma E.2 (multi-site to single-site commutator norm).** Let $H$ be an arbitrary Hermitian $n$-qubit Hamiltonian, $\beta\ge0$, $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$ and $\|X\|_\rho^2=\langle X,X\rangle_\rho$. Suppose $A_1,A_2$ satisfy
--
--   $$\big\|e^{-zH/4}A_b\,e^{zH/4}\big\|\le c_\beta\qquad(b\in\{1,2\},\ z\in\{-\beta,\beta\})$$
--
--   for some $c_\beta\in\mathbb R$ (operator norm). Then for every $O$,
--
--   $$\|[A_1A_2,O]\|_\rho^2\ \le\ 2c_\beta^2\big(\|[A_1,O]\|_\rho^2+\|[A_2,O]\|_\rho^2\big).$$
--
--   **Formalization Note** $\|\cdot\|_\rho$ is the published `SysBathGibbs.kmsNorm`.
--
--   Differences from the source:
--   - reading: β ∈ R⁺ → β ≥ 0; reason: the standing range of the paper (Theorem 1.1: 'Fix an inverse temperature β ≥ 0'); the statement at β = 0 is included
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma E.2, p. 50

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Definitions.hex_e1.hex_14.Def_SysBathGibbs_KMS

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Lemma E.2** (p. 50). For an arbitrary Hermitian `n`-qubit Hamiltonian `H`, `β ≥ 0` and
`ρ ∝ e^{−βH}`: if `‖e^{−zH/4} A_b e^{zH/4}‖ ≤ c` for `b ∈ {1,2}` and `z ∈ {−β, β}`, then for every `O`,
`‖[A₁A₂, O]‖²_ρ ≤ 2c² (‖[A₁, O]‖²_ρ + ‖[A₂, O]‖²_ρ)`. -/
theorem lemma_E_2 (n : ℕ) (H : Op n) (hH : H.IsHermitian) (β : ℝ) (hβ : 0 ≤ β) (c : ℝ)
    (A₁ A₂ : Op n)
    (hA : ∀ A ∈ ({A₁, A₂} : Set (Op n)), ∀ z ∈ ({-β, β} : Set ℝ),
      opNorm (NormedSpace.exp ((-((z / 4 : ℝ) : ℂ)) • H) * A *
        NormedSpace.exp (((z / 4 : ℝ) : ℂ) • H)) ≤ c)
    (O : Op n) :
    SysBathGibbs.kmsNorm β H (A₁ * A₂ * O - O * (A₁ * A₂)) ^ 2 ≤
      2 * c ^ 2 * (SysBathGibbs.kmsNorm β H (A₁ * O - O * A₁) ^ 2 +
        SysBathGibbs.kmsNorm β H (A₂ * O - O * A₂) ^ 2) := by sorry

end DaviesMFHeis
