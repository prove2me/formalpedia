-- Prove2me | Theorems.hex_1a.hex_de.Thm_MadhokDiscord_single_copy
-- name    : MadhokDiscord.single_copy
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:54.018835+00:00
-- url     : https://prove2.me/theorems/1ade7195-ffcb-51f7-a5c2-069bc5a31b88
-- title:
--   Single-copy cases — discord is additive on tensor powers ($\overline{\mathcal D}=\mathcal D$) for pure, separable and two-qubit Bell-diagonal states
-- statement:
--   For each of the following classes of states, discord is additive on tensor powers, $\mathcal D(\rho^{\otimes n})=n\,\mathcal D(\rho)$ for every $n\ge1$, so $\mathcal D(\rho^{\otimes n})/n\to\mathcal D(\rho)$ and the regularized discord (the rate of the asymptotic task) equals the single-copy discord, $\overline{\mathcal D}(\rho)=\mathcal D(\rho)$:
--   (i) pure states $\rho_{AB}=|\psi\rangle\langle\psi|$;
--   (ii) separable states $\rho_{AB}=\sum_kq_k\sigma_k\otimes\tau_k$;
--   (iii) two-qubit Bell-diagonal states $\rho=\sum_{k=0}^3\lambda_k|\beta_k\rangle\langle\beta_k|$.
--
--   Differences from the source:
--   - reading: 'the rate of asymptotic state merging can be identified with the quantum discord of a single copy'; a 'single-letter' definition; 'discord is additive' → ∀ n ≥ 1, D(ρ^{⊗n}) = n·D(ρ), D(ρ^{⊗n})/n → D(ρ) and discordReg ρ = D(ρ); reason: additivity on tensor powers is what the paper's 'additive' and 'single-letter' mean here; it implies D̄ = D
--   - encoding: separable states → finite convex combinations Σ_k q_k σ_k ⊗ τ_k of products of density matrices; reason: finite decompositions suffice in finite dimension (Carathéodory)
-- source:
--   Madhok, Datta, Interpreting quantum discord through quantum state merging, arXiv:1008.4135v2, Single-copy cases, p. 4

import Definitions.hex_3e.hex_57.Def_MadhokDiscord_StateClasses

open Filter Topology

namespace MadhokDiscord

/-- **Single-copy cases** (Madhok, Datta, arXiv:1008.4135v2, p. 4): for (i) pure states,
(ii) separable states and (iii) two-qubit Bell-diagonal states, discord is additive on tensor
powers, `D(ρ^{⊗n}) = n·D(ρ)` for every `n ≥ 1`, so that `D(ρ^{⊗n})/n → D(ρ)` and the regularized
discord (the rate of the asymptotic task) equals the single-copy discord, `D̄(ρ) = D(ρ)`. -/
theorem single_copy {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    -- (i) pure states
    (∀ ψ : EuclideanSpace ℂ (A × B), ‖ψ‖ = 1 →
      (∀ n : ℕ, 1 ≤ n → discord (tensorPow (QAlgorithms.pureDensity ψ) n) =
          n * discord (QAlgorithms.pureDensity ψ)) ∧
      Tendsto (fun n : ℕ => discord (tensorPow (QAlgorithms.pureDensity ψ) n) / n) atTop
        (𝓝 (discord (QAlgorithms.pureDensity ψ))) ∧
      discordReg (QAlgorithms.pureDensity ψ) = discord (QAlgorithms.pureDensity ψ)) ∧
    -- (ii) separable states
    (∀ ρ : Matrix (A × B) (A × B) ℂ, IsSeparable ρ →
      (∀ n : ℕ, 1 ≤ n → discord (tensorPow ρ n) = n * discord ρ) ∧
      Tendsto (fun n : ℕ => discord (tensorPow ρ n) / n) atTop (𝓝 (discord ρ)) ∧
      discordReg ρ = discord ρ) ∧
    -- (iii) two-qubit Bell-diagonal states
    (∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsBellDiagonal ρ →
      (∀ n : ℕ, 1 ≤ n → discord (tensorPow ρ n) = n * discord ρ) ∧
      Tendsto (fun n : ℕ => discord (tensorPow ρ n) / n) atTop (𝓝 (discord ρ)) ∧
      discordReg ρ = discord ρ) := by sorry

end MadhokDiscord
