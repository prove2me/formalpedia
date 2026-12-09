-- Prove2me | Theorems.hex_06.hex_88.Thm_Suzuki2026_exact_rigidity
-- name    : Suzuki2026.exact_rigidity
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:02:19.870063+00:00
-- url     : https://prove2.me/theorems/0688405c-e306-5c3e-960d-1f194384c6f9
-- title:
--   Theorem 1: exact rigidity of optimal $(n,n-1)$ QRACs
-- statement:
--   Let $n\ge2$, $k\le2^{n-1}$, $\rho_x$ density matrices and $O_i$ bit observables on $\mathbb C^k$ with $\bar b=\beta_\star$. Then $k=2^{n-1}$, every $\rho_x$ is pure ($\rho_x^2=\rho_x$), $S=I/2^{n-1}$, and there is $V:\mathbb C^N\to\mathbb C^k$ with $VV^\dagger=I$, $V^\dagger V=P_0$ (a unitary from the range of $P_0$ onto $\mathbb C^k$) such that $\rho_x=V\rho_x^{\rm can}V^\dagger$ and $O_i=VO_i^{\rm can}V^\dagger$ for all $x,i$; every vector $\psi$ with $\rho_x=|\psi\rangle\langle\psi|$ equals $e^{i\theta}V\psi_x^{\rm can}$ for some real $\theta$; and $\chi_i(x)\operatorname{Tr}(\rho_xO_i)=\beta_\star$ for all $x,i$.
-- source:
--   T. Suzuki, Exact Rigidity of Optimal (n,n-1) Quantum Random Access Codes, arXiv:2612.05055v1 (2026), Section 2.5, Theorem 1

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib

namespace Suzuki2026

open Matrix

theorem exact_rigidity {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ 2 ^ (n - 1))
    (ρ : Bits n → Matrix (Fin k) (Fin k) ℂ) (O : Fin n → Matrix (Fin k) (Fin k) ℂ)
    (hρ : ∀ x, IsDensity (ρ x)) (hO : ∀ i, IsBitObservable (O i))
    (hopt : avgBias ρ O = betaStar n) :
    k = 2 ^ (n - 1) ∧ (∀ x, ρ x * ρ x = ρ x) ∧
      avgState ρ = ((2 : ℂ) ^ (n - 1))⁻¹ • (1 : Matrix (Fin k) (Fin k) ℂ) ∧
      ∃ V : Matrix (Fin k) (Bits n) ℂ, V * Vᴴ = 1 ∧ Vᴴ * V = P0 n ∧
        (∀ x, ρ x = V * rhoCan x * Vᴴ) ∧ (∀ i, O i = V * OCan i * Vᴴ) ∧
        (∀ x (ψ : Fin k → ℂ), ρ x = Matrix.vecMulVec ψ (star ψ) →
          ∃ θ : ℝ, ψ = Complex.exp ((θ : ℂ) * Complex.I) • (V *ᵥ psiCan x)) ∧
        ∀ x i, chi i x * (ρ x * O i).trace = betaStar n := by sorry

end Suzuki2026
