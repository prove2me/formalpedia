-- Prove2me | Theorems.hex_31.hex_75.Thm_AgnosticTNS_Aux_S23_postselected_states
-- name    : AgnosticTNS.Aux.S23.postselected_states
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:41:20.812129+00:00
-- url     : https://prove2.me/theorems/3175ebab-a81c-4597-8801-98f09b9eea6e
-- title:
--   Postselected reduced states: $\mathrm{tr}\,\sigma_{K,A}=\mu_K\in[0,1]$ and $\rho_{K,A}$ is a state (Section 2.3)
-- statement:
--   These are the basic facts behind the notation of Section 2.3 of Caro–McHugh–Strelchuk (tomography after postselection).
--
--   Let $\rho$ be an $n$-qudit density operator, let $K$ be the linear map describing the successful branch of a known postselection procedure, with $K^\dagger K\le I$, and let $A\subseteq[n]$. Write
--   $$
--   \sigma_{K,A}(\rho)=\operatorname{tr}_{[n]\setminus A}\bigl(K\rho K^\dagger\bigr),\qquad \mu_K(\rho)=\operatorname{tr}\bigl(K\rho K^\dagger\bigr).
--   $$
--   Then:
--
--   1. $\sigma_{K,A}(\rho)$ is positive semidefinite and $\operatorname{tr}\sigma_{K,A}(\rho)=\mu_K(\rho)$;
--   2. $0\le\mu_K(\rho)\le1$, so $\mu_K(\rho)$ is a probability (the success probability);
--   3. if $\mu_K(\rho)>0$, the normalised reduced state $\rho_{K,A}=\sigma_{K,A}(\rho)/\mu_K(\rho)$ is a density operator, i.e. positive semidefinite with unit trace.
--
--   These facts make Corollary 2.7 applicable: $\sigma_{K,A}(\rho)=\mu_K(\rho)\,\rho_{K,A}$ is estimated by combining tomography of $\rho_{K,A}$ with an estimate of $\mu_K(\rho)$.
--
--   **Formalization Note** $K^\dagger K\le I$ is stated as positive semidefiniteness of $I-K^\dagger K$; the partial trace is the platform definition `AgnosticTNS.ptrace`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Section 2.3 (Tomography after postselection), p.14

import Mathlib
import Definitions.hex_1a.hex_ba.Def_AgnosticTNS_ptrace
open Matrix Classical
open scoped ComplexOrder
open AgnosticTNS

namespace AgnosticTNS.Aux.S23

theorem postselected_states {n d : ℕ} (K ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (A : Finset (Fin n))
    (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) (hK : (1 - Kᴴ * K).PosSemidef) :
    (ptrace A (K * ρ * Kᴴ)).PosSemidef ∧
    (ptrace A (K * ρ * Kᴴ)).trace.re = (K * ρ * Kᴴ).trace.re ∧
    0 ≤ (K * ρ * Kᴴ).trace.re ∧ (K * ρ * Kᴴ).trace.re ≤ 1 ∧
    (0 < (K * ρ * Kᴴ).trace.re →
      (((K * ρ * Kᴴ).trace.re⁻¹ : ℝ) • ptrace A (K * ρ * Kᴴ)).PosSemidef ∧
      (((K * ρ * Kᴴ).trace.re⁻¹ : ℝ) • ptrace A (K * ρ * Kᴴ)).trace.re = 1) := by sorry

end AgnosticTNS.Aux.S23
